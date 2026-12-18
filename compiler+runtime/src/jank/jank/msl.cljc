(ns jank.msl
  "Compiles a Clojure subset to Metal Shading Language. Runs on jank, bb and the JVM."
  (:require [clojure.string :as str]))

(def ^:private builtins
  #{"+" "-" "*" "/" "<" ">" "<=" ">=" "=" "not" "and" "or" "inc" "dec" "min" "max"
    "float" "float2" "float3" "float4" "int" "int2" "uint" "uint2" "uint3" "bool"
    "dot" "normalize" "saturate" "exp" "exp2" "log" "sqrt" "rsqrt" "mix" "clamp" "abs" "length"
    "cross" "distance" "sin" "cos" "tan" "fract" "floor" "ceil" "pow" "step" "smoothstep" "fma"
    "sign" "sample" "width" "height" "write!"})

(def ^:private ctors #{"float" "float2" "float3" "float4" "int" "int2" "uint" "uint2" "uint3" "bool"})

(def ^:private infix
  {"+" ["+" 70] "-" ["-" 70] "*" ["*" 80] "/" ["/" 80]
   "<" ["<" 60] ">" [">" 60] "<=" ["<=" 60] ">=" [">=" 60]
   "=" ["==" 55] "and" ["&&" 40] "or" ["||" 30]})

(def ^:private sampler-args
  {:normalized "coord::normalized" :pixel "coord::pixel"
   :clamp-to-edge "address::clamp_to_edge" :repeat "address::repeat"
   :linear "filter::linear" :nearest "filter::nearest"})

(defn- mname [s]
  (-> (str s) (str/replace "-" "_") (str/replace "!" "") (str/replace "?" "")))

(defn- line-of [form]
  (when (seq? form)
    (let [m (meta form)]
      (or (:line m) (-> m :jank/source :start :line)))))

(defn- fail [line msg]
  (throw (ex-info msg {:msl/line line})))

;; jank reads ^float3 as {:tag (quote float3)}, Clojure as {:tag float3}.
(defn- tag-of [sym]
  (when-let [t (:tag (meta sym))]
    (str (if (seq? t) (second t) t))))

(defn- dim [t] (get {\2 2 \3 3 \4 4} (last t) 1))
(defn- scalar [t] (if (= 1 (dim t)) t (subs t 0 (dec (count t)))))

;; Hosts print doubles differently (1.0E-4, 1e-04), so rebuild the text from its digits,
;; in the JVM's layout: plain within [1e-3, 1e7), scientific outside.
(defn- float-text [x]
  (let [[m e] (str/split (str/lower-case (str x)) #"e")
        neg (str/starts-with? m "-")
        [i f] (str/split (if neg (subs m 1) m) #"\.")
        digits (str i f)
        lead (count (take-while #(= \0 %) digits))
        digits (str/replace (subs digits lead) #"0+$" "")
        point (- (+ (count i) (if e (parse-long (str/replace e "+" "")) 0)) lead)]
    (str (when neg "-")
         (cond
           (empty? digits) "0.0"
           (not (< -3 point 8)) (str (subs digits 0 1) "." (if (next digits) (subs digits 1) "0")
                                     "e" (dec point))
           (pos? point) (let [d (str digits (apply str (repeat (- point (count digits)) "0")))]
                          (str (subs d 0 point) "." (if (> (count d) point) (subs d point) "0")))
           :else (str "0." (apply str (repeat (- point) "0")) digits))
         "f")))

(defn- void-const? [n] (and (= :const (:op n)) (nil? (:text n))))
(def ^:private void-node {:op :const :text nil :type "void"})

(defn- declare-local [env sym type]
  (let [base (mname sym)
        k (get @(:used env) base 0)
        n (if (zero? k) base (str base "_" k))]
    (swap! (:used env) assoc base (inc k))
    [n (assoc-in env [:locals sym] {:name n :type type})]))

(declare an)

(defn- an-body [env forms line]
  (let [n (count forms)
        nodes (vec (map-indexed #(an (assoc env :tail? (and (:tail? env) (= %1 (dec n)))) %2) forms))]
    (case n
      0 void-node
      1 (first nodes)
      {:op :do :exprs nodes :type (:type (peek nodes)) :line line})))

(defn- if-node [line test then else]
  {:op :if :test test :then then :else else :line line
   :type (let [t (:type then)] (if (and t (not= t "void")) t (if else (:type else) t)))})

(defn- an-let [env [head bindings & body] line]
  (when-not (and (vector? bindings) (even? (count bindings)))
    (fail line (str head " needs a vector of binding pairs")))
  (let [loop? (contains? #{"loop" "loop*"} (name head))
        [env' pairs] (reduce (fn [[e ps] [sym init]]
                               (when-not (simple-symbol? sym)
                                 (fail line (str "unsupported binding form " (pr-str sym))))
                               (let [v (an (assoc e :tail? false) init)
                                     t (or (tag-of sym) (:type v))
                                     _ (when (contains? #{nil "void"} t)
                                         (fail (or (:line v) line) (str "cannot infer a type for " sym)))
                                     [n e2] (declare-local e sym t)]
                                 [e2 (conj ps [n t v])]))
                             [env []]
                             (partition 2 bindings))
        body (an-body (cond-> env' loop? (assoc :loop (count pairs) :tail? true)) body line)]
    {:op :let :loop? loop? :pairs pairs :body body :type (:type body) :line line}))

(defn- an-field [env [k obj & more] line]
  (when (or (nil? obj) more)
    (fail line (str k " takes exactly one argument")))
  (let [o (an (assoc env :tail? false) obj)
        t (:type o)
        f (name k)
        fields (get-in env [:reg :structs t])]
    {:op :field :obj o :field (mname f) :line line
     :type (cond
             fields (or (get fields f) (fail line (str t " has no field " f)))
             (and t (<= (count f) 4) (every? (set "xyzwrgba") f)) (let [s (scalar t)]
                                                                    (if (= 1 (count f)) s (str s (count f))))
             :else (fail line (str "unsupported field access " k " on " t)))}))

(defn- call-type [env f ts]
  (cond
    (contains? #{"<" ">" "<=" ">=" "=" "and" "or" "not"} f) "bool"
    (contains? #{"dot" "length" "distance"} f) (scalar (first ts))
    (ctors f) f
    (= f "sample") "float4"
    (contains? #{"width" "height"} f) "uint"
    (= f "write!") "void"
    (get-in env [:reg :fns f]) (get-in env [:reg :fns f])
    :else (reduce (fn [best t]
                    (if (or (> (dim t) (dim best)) (and (= (dim t) (dim best)) (= (scalar t) "float")))
                      t
                      best))
                  (or (first ts) "float")
                  ts)))

(defn- an-seq [env form line]
  (let [[head & args] form
        h (when (symbol? head) (name head))
        sub (assoc env :tail? false)]
    (cond
      (keyword? head) (an-field env form line)
      (contains? #{"let" "let*" "loop" "loop*"} h) (an-let env form line)
      (= h "do") (an-body env args line)
      (= h "if") (do (when-not (<= 2 (count args) 3)
                       (fail line "if takes a test, a then and an optional else"))
                     (if-node line (an sub (first args)) (an env (second args))
                              (when (= 3 (count args)) (an env (nth args 2)))))
      (= h "when") (if-node line (an sub (first args)) (an-body env (rest args) line) nil)
      (= h "when-not") (if-node line (an sub (first args)) void-node (an-body env (rest args) line))
      (= h "if-not") (if-node line (an sub (first args)) (an env (nth args 2 nil)) (an env (second args)))
      (= h "cond") (do (when (odd? (count args))
                         (fail line "cond needs an even number of forms"))
                       (reduce (fn [else [test then]]
                                 (if (or (keyword? test) (true? test))
                                   (an env then)
                                   (if-node (or (line-of test) line) (an sub test) (an env then) else)))
                               nil
                               (reverse (partition 2 args))))
      (= h "recur") (do (when-not (:loop env) (fail line "recur outside loop"))
                        (when-not (:tail? env) (fail line "recur not in tail position"))
                        (when-not (= (count args) (:loop env))
                          (fail line (str "recur takes " (:loop env) " arguments, got " (count args))))
                        {:op :recur :args (mapv #(an sub %) args) :line line})
      (and h (not (get-in env [:locals head]))
           (or (builtins h) (get-in env [:reg :fns h])))
      (let [as (mapv #(an sub %) args)]
        (when (and (infix h) (not= h "-") (< (count as) 2))
          (fail line (str h " needs at least two arguments")))
        {:op :call :fn h :args as :line line :type (call-type env h (map :type as))})
      :else (fail line (str "unsupported form " (pr-str head))))))

(defn- an [env form]
  (let [line (or (line-of form) (:line env))
        env (assoc env :line line)]
    (cond
      (seq? form) (an-seq env form line)
      (symbol? form) (cond
                       (get-in env [:locals form]) (assoc (get-in env [:locals form]) :op :local)
                       (= form 'pi) {:op :global :name "M_PI_F" :type "float"}
                       (contains? (get-in env [:reg :samplers]) (str form))
                       {:op :global :name (mname form) :type "sampler"}
                       :else (fail line (str "unable to resolve symbol " form)))
      (float? form) {:op :const :text (float-text form) :type "float"}
      (integer? form) {:op :const :text (str form) :type "int"}
      (boolean? form) {:op :const :text (str form) :type "bool"}
      (nil? form) void-node
      :else (fail line (str "unsupported literal " (pr-str form))))))

(def ^:private ^:dynamic *em* nil)

(defn- out! [s] (swap! (:out *em*) conj s))

(defn- emit-line [s]
  (out! (str (apply str (repeat (* 4 @(:ind *em*)) " ")) s "\n")))

(defn- mark [n]
  (let [l (:line n)]
    (when (and l (not= l @(:last *em*)))
      (out! (str "#line " l " \"" (:file *em*) "\"\n"))
      (reset! (:last *em*) l))))

(declare ex)

(defn- paren [n p]
  (let [[s q] (ex n)]
    (if (>= q p) s (str "(" s ")"))))

(defn- arg-list [ns] (str/join ", " (map #(first (ex %)) ns)))

(defn- ex [n]
  (case (:op n)
    :const [(:text n) 100]
    (:local :global) [(:name n) 100]
    :field [(str (paren (:obj n) 100) "." (:field n)) 100]
    :if [(str (paren (:test n) 21) " ? " (paren (:then n) 21) " : " (paren (:else n) 20)) 20]
    :call (let [f (:fn n)
                [a b :as as] (:args n)]
            (cond
              (and (= f "-") (= 1 (count as))) [(str "-" (paren a 90)) 90]
              (= f "not") [(str "!" (paren a 90)) 90]
              (= f "inc") [(str (paren a 70) " + 1") 70]
              (= f "dec") [(str (paren a 70) " - 1") 70]
              (infix f) (let [[op p] (infix f)]
                          [(str/join (str " " op " ") (cons (paren a p) (map #(paren % (inc p)) (rest as))))
                           p])
              (and (contains? #{"min" "max"} f) (> (count as) 2))
              [(reduce #(str f "(" %1 ", " (first (ex %2)) ")")
                       (str f "(" (first (ex a)) ", " (first (ex b)) ")")
                       (drop 2 as))
               100]
              (= f "sample") [(str (paren a 100) ".sample(" (arg-list (rest as)) ")") 100]
              (contains? #{"width" "height"} f) [(str (paren a 100) ".get_" f "()") 100]
              (= f "write!") [(str (paren a 100) ".write(" (arg-list (rest as)) ")") 100]
              :else [(str (mname f) "(" (arg-list as) ")") 100]))
    (fail (:line n) (str "a " (name (:op n)) " cannot be used as a value here"))))

(defn- simple? [n]
  (case (:op n)
    :const (some? (:text n))
    (:local :global) true
    :field (simple? (:obj n))
    :call (every? simple? (:args n))
    :if (boolean (and (simple? (:test n)) (simple? (:then n)) (:else n) (simple? (:else n))))
    false))

(defn- subnodes [n]
  (tree-seq map? (fn [m] (filter #(and (map? %) (:op %)) (flatten (vec (vals m))))) n))

(defn- has-recur? [n] (boolean (some #(= :recur (:op %)) (subnodes n))))

(defn- tails-all-recur? [n]
  (case (:op n)
    :recur true
    :if (boolean (and (tails-all-recur? (:then n)) (:else n) (tails-all-recur? (:else n))))
    :let (tails-all-recur? (:body n))
    :do (tails-all-recur? (peek (:exprs n)))
    false))

(defn- indented [f]
  (swap! (:ind *em*) inc)
  (f)
  (swap! (:ind *em*) dec))

(defn- finish [n t]
  (when-not (void-const? n)
    (mark n)
    (let [s (first (ex n))]
      (emit-line (case (:kind t)
                   :ret (str "return " s ";")
                   :assign (str (:var t) " = " s ";")
                   :discard (str s ";")))))
  (when (and (:brk t) (not= :ret (:kind t)))
    (emit-line "break;")))

(declare st)

;; Assign a var once no other pending value still reads it; temporaries break cycles.
(defn- st-recur [n]
  (mark n)
  (let [{:keys [vars falls?]} (peek @(:loops *em*))
        pending (vec (keep (fn [[[v ty] a]]
                             (let [s (first (ex a))]
                               (when (not= s v)
                                 {:var v :type ty :val s
                                  :reads (set (keep #(when (= :local (:op %)) (:name %)) (subnodes a)))})))
                           (map vector vars (:args n))))
        idx (range (count pending))]
    (loop [done #{}]
      (when (< (count done) (count pending))
        (let [done' (reduce (fn [d i]
                              (let [p (pending i)]
                                (if (or (d i)
                                        (some #(and (not= % i) (not (d %)) ((:reads (pending %)) (:var p))) idx))
                                  d
                                  (do (emit-line (str (:var p) " = " (:val p) ";"))
                                      (conj d i)))))
                            done
                            idx)]
          (if (= done' done)
            (let [left (map pending (remove done idx))]
              (doseq [p left]
                (emit-line (str (:type p) " " (:var p) "_next = " (:val p) ";")))
              (doseq [p left]
                (emit-line (str (:var p) " = " (:var p) "_next;"))))
            (recur done')))))
    (when-not falls?
      (emit-line "continue;"))))

(defn- in-loop [ctx f]
  (swap! (:loops *em*) conj ctx)
  (indented f)
  (swap! (:loops *em*) pop))

(defn- st-let [n t]
  (doseq [[v ty init] (:pairs n)]
    (if (simple? init)
      (do (mark init)
          (emit-line (str ty " " v " = " (first (ex init)) ";")))
      (do (emit-line (str ty " " v ";"))
          (st init {:kind :assign :var v}))))
  (let [body (:body n)
        ctx {:vars (mapv #(subvec % 0 2) (:pairs n))}]
    (cond
      (not (:loop? n)) (st body t)
      (and (= :if (:op body)) (tails-all-recur? (:then body)) (:else body)
           (not (has-recur? (:else body))))
      (do (mark (:test body))
          (emit-line (str "while (" (first (ex (:test body))) ") {"))
          (in-loop (assoc ctx :falls? true) #(st (:then body) {:kind :discard}))
          (emit-line "}")
          (st (:else body) t))
      :else (do (emit-line "while (true) {")
                (in-loop ctx #(st body (assoc t :brk (not= :ret (:kind t)))))
                (emit-line "}")))))

(defn- st-if [n t]
  (if (and (simple? n) (not (has-recur? n)))
    (finish n t)
    (do (mark (:test n))
        (emit-line (str "if (" (first (ex (:test n))) ") {"))
        (indented #(st (:then n) t))
        (loop [el (:else n)]
          (cond
            (and (or (nil? el) (void-const? el)) (not (:brk t))) nil
            (= :if (:op el)) (do (emit-line (str "} else if (" (first (ex (:test el))) ") {"))
                                 (indented #(st (:then el) t))
                                 (recur (:else el)))
            :else (do (emit-line "} else {")
                      (indented #(st (or el void-node) t)))))
        (emit-line "}"))))

(defn- st [n t]
  (case (:op n)
    :recur (st-recur n)
    :do (do (doseq [x (pop (:exprs n))]
              (st x {:kind :discard}))
            (st (peek (:exprs n)) t))
    :let (st-let n t)
    :if (st-if n t)
    (finish n t)))

(defn- line-directive [form file]
  (if-let [l (line-of form)]
    (str "#line " l " \"" file "\"\n")
    ""))

(defn- helper-param [reg line p]
  (let [t (or (tag-of p) (fail line (str "parameter " p " needs a type tag")))
        n (mname p)]
    [p t (cond
           (str/starts-with? t "texture") (str t "<float> " n)
           (get-in reg [:structs t]) (str "constant " t "& " n)
           :else (str t " " n))]))

(defn- kernel-param [line [p [kind a b :as spec]]]
  (let [n (mname p)]
    (case (str kind)
      ("texture2d" "texture3d") [p (str kind) (str kind "<float, access::" (name b) "> " n " [[texture(" a ")]]")]
      "constant" [p (str a) (str "constant " a "& " n " [[buffer(" b ")]]")]
      "thread-position-in-grid" [p (str a) (str a " " n " [[thread_position_in_grid]]")]
      (fail line (str "unsupported kernel parameter " (pr-str spec))))))

(defn- emit-fn [reg file [_ nm params & body :as form] kernel?]
  (let [line (line-of form)
        _ (when-not (and (simple-symbol? nm) (vector? params))
            (fail line "expected a name and a parameter vector"))
        ps (if kernel?
             (mapv #(kernel-param line %) (partition 2 params))
             (mapv #(helper-param reg line %) params))
        env (reduce (fn [e [p t]] (second (declare-local e p t)))
                    {:reg reg :used (atom {}) :line line}
                    ps)
        node (an-body env body line)
        ret (:type node)
        em {:out (atom []) :ind (atom 1) :last (atom -1) :loops (atom []) :file file}]
    (when (and kernel? (not= ret "void"))
      (fail line (str "a kernel must not return a value, this one returns " ret)))
    (when (nil? ret)
      (fail line "cannot infer the return type"))
    (binding [*em* em]
      (st node {:kind (if (= ret "void") :discard :ret)}))
    [(assoc-in reg [:fns (str nm)] ret)
     (str (line-directive form file)
          (if kernel? "kernel void " (str "static inline " ret " "))
          (mname nm) "(" (str/join ", " (map #(nth % 2) ps)) ") {\n"
          (apply str @(:out em)) "}\n")]))

(defn- emit-form [reg file form]
  (let [line (line-of form)
        [head nm & more] (when (seq? form) form)]
    (case (str head)
      "defstruct" (let [fields (first more)]
                    [(assoc-in reg [:structs (str nm)]
                               (into {} (map (fn [f]
                                               [(str f) (or (tag-of f)
                                                            (fail line (str "field " f " needs a type tag")))])
                                             fields)))
                     (str (line-directive form file) "struct " nm " {\n"
                          (apply str (map #(str "    " (tag-of %) " " (mname %) ";\n") fields))
                          "};\n")])
      "defsampler" [(update reg :samplers conj (str nm))
                    (str (line-directive form file) "constexpr sampler " (mname nm) "("
                         (str/join ", " (map #(or (sampler-args %) (fail line (str "unknown sampler option " %)))
                                             more))
                         ");\n")]
      "defn" (emit-fn reg file form false)
      "defkernel" (emit-fn reg file form true)
      (fail line (str "unsupported top-level form " (pr-str (or head form)))))))

(defn- read-forms [src]
  (let [s (str "[" src "\n]")]
    #?(:jank (read-string s)
       :default (read (clojure.lang.LineNumberingPushbackReader. (java.io.StringReader. s))))))

(defn compile-source
  "Returns the MSL text for the shader source `src`; `file` names it in #line directives."
  [src file]
  (let [[_ texts] (reduce (fn [[reg texts] form]
                            (let [[reg' text] (emit-form reg file form)]
                              [reg' (conj texts text)]))
                          [{:structs {} :fns {} :samplers #{}} []]
                          (read-forms src))]
    (str "#include <metal_stdlib>\nusing namespace metal;\n\n" (str/join "\n" texts))))

(defn- compile-file [in out]
  (let [file (last (str/split in #"/"))
        text (try
               (compile-source (slurp in) file)
               (catch #?(:jank cpp/jank.runtime.object_ref :default Exception) e
                 (if-let [l (:msl/line (ex-data e))]
                   (throw (ex-info (str file ":" l ": " (ex-message e)) {}))
                   (throw e))))]
    (if out (spit out text) (print text))))

(defn- sleep-ms [ms]
  #?(:jank (cpp/jank.runtime.sleep ms)
     :default (Thread/sleep (long ms))))

(defn- quit [code]
  #?(:jank (cpp/std.exit (cpp/cast cpp/int code))
     :default (System/exit code)))

(defn -main
  "msl <in.clj> [-o <out.metal>] [--watch]. --watch recompiles on every change and writes
  <out>.done after each attempt."
  [& args]
  (let [opts (loop [[a & more] args, m {}]
               (case a
                 nil m
                 "-o" (recur (rest more) (assoc m :out (first more)))
                 "--watch" (recur more (assoc m :watch true))
                 (recur more (assoc m :in a))))
        {:keys [in out watch]} opts
        report #(binding [*out* *err*] (println (ex-message %)))]
    (when-not in
      (binding [*out* *err*] (println "usage: msl <in.clj> [-o <out.metal>] [--watch]"))
      (quit 2))
    (if-not watch
      (try
        (compile-file in out)
        (catch #?(:jank cpp/jank.runtime.object_ref :default Exception) e
          (report e)
          (quit 1)))
      (loop [prev nil, n 0]
        (let [src (slurp in)]
          (if (= src prev)
            (do (sleep-ms 2) (recur prev n))
            (do (try
                  (compile-file in out)
                  (catch #?(:jank cpp/jank.runtime.object_ref :default Exception) e
                    (report e)))
                (spit (str out ".done") (str (inc n)))
                (recur src (inc n)))))))))
