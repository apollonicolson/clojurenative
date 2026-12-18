#include <algorithm>
#include <random>

#include <jank/runtime/core/math.hpp>
#include <jank/runtime/visit.hpp>
#include <jank/runtime/core/make_box.hpp>
#include <jank/util/fmt/print.hpp>

namespace jank::runtime
{
  i64 to_i64(object_ref const o)
  {
    if(detail::is_tagged_small_int(o.raw()))
    {
      return detail::as_integer(o.raw());
    }

    if(auto const i{ dyn_cast<obj::integer>(o) }; i.is_some())
    {
      return i->data;
    }

    if(auto const bi{ dyn_cast<obj::big_integer>(o) }; bi.is_some())
    {
      return bi->to_integer();
    }

    throw std::runtime_error{ util::format(
      "An `integer` value was required here, but a `{}` was provided.",
      object_type_str(o.get_type())) };
  }

  f64 to_f64(object_ref const o)
  {
    if(detail::is_tagged_small_real(o.raw()))
    {
      return detail::as_real(o.raw());
    }

    if(auto const i{ dyn_cast<obj::real>(o) }; i.is_some())
    {
      return i->data;
    }

    throw std::runtime_error{ util::format(
      "A `real` value was required here, but a `{}` was provided.",
      object_type_str(o.get_type())) };
  }

  object_ref promoting_add(object_ref const l, object_ref const r)
  {
    return visit_number_like(
      [](auto const typed_l, auto const r) -> object_ref {
        using LT = typename decltype(typed_l)::value_type;

        if constexpr(jtl::is_any_same<LT, obj::real, obj::small_real>)
        {
          if(std::isnan(to_real(typed_l)))
          {
            return jank_nan;
          }
        }

        return visit_number_like(
          [](auto const typed_r, auto const &l_val) -> object_ref {
            using RT = typename decltype(typed_r)::value_type;

            if constexpr(jtl::is_any_same<RT, obj::real, obj::small_real>)
            {
              if(std::isnan(to_real(typed_r)))
              {
                return jank_nan;
              }
              if constexpr(jtl::is_any_same<LT, obj::real, obj::small_real>)
              {
                auto const r_val(to_real(typed_r));
                if(std::isinf(l_val) && std::isinf(r_val) && l_val != r_val)
                {
                  return jank_nan;
                }
              }
            }

            if constexpr(jtl::is_any_same<LT, obj::integer, obj::small_integer>
                         && jtl::is_any_same<RT, obj::integer, obj::small_integer>)
            {
              i64 res{};

              if(static_cast<bool>(__builtin_add_overflow(l_val, typed_r->data, &res)))
              {
                native_big_integer const l{ l_val };
                return make_box<obj::big_integer>(l + typed_r->data);
              }

              return make_box(res);
            }
            else
            {
              return make_box(l_val + typed_r->data);
            }
          },
          r,
          typed_l->data);
      },
      l,
      r);
  }

  object_ref promoting_sub(object_ref const l, object_ref const r)
  {
    return visit_number_like(
      [](auto const typed_l, auto const r) -> object_ref {
        using LT = typename decltype(typed_l)::value_type;

        return visit_number_like(
          [](auto const typed_r, auto const &l_val) -> object_ref {
            using RT = typename decltype(typed_r)::value_type;

            if constexpr(jtl::is_any_same<LT, obj::integer, obj::small_integer>
                         && jtl::is_any_same<RT, obj::integer, obj::small_integer>)
            {
              i64 res{};

              if(__builtin_sub_overflow(l_val, typed_r->data, &res))
              {
                native_big_integer const l{ l_val };
                return make_box<obj::big_integer>(l - typed_r->data);
              }

              return make_box(res);
            }
            else
            {
              return make_box(l_val - typed_r->data);
            }
          },
          r,
          typed_l->data);
      },
      l,
      r);
  }

  object_ref promoting_mul(object_ref const l, object_ref const r)
  {
    return visit_number_like(
      [](auto const typed_l, auto const r) -> object_ref {
        using LT = typename decltype(typed_l)::value_type;

        return visit_number_like(
          [](auto const typed_r, auto const &l_val) -> object_ref {
            using RT = typename decltype(typed_r)::value_type;

            if constexpr(jtl::is_any_same<LT, obj::integer, obj::small_integer>
                         && jtl::is_any_same<RT, obj::integer, obj::small_integer>)
            {
              i64 res{};

              if(__builtin_mul_overflow(l_val, typed_r->data, &res))
              {
                native_big_integer const l{ l_val };
                return make_box<obj::big_integer>(l * typed_r->data);
              }

              return make_box(res);
            }
            else
            {
              return make_box(l_val * typed_r->data);
            }
          },
          r,
          typed_l->data);
      },
      l,
      r);
  }

  static f64 rem(f64 const l, f64 const r)
  {
    if(r == 0)
    {
      throw std::runtime_error{ "Division by zero is not permitted." };
    }
    else if(std::isnan(l))
    {
      throw std::runtime_error{ "`##NaN` is not permitted as `num` parameter to `rem`." };
    }
    else if(std::isinf(l))
    {
      throw std::runtime_error{ "`##Inf` is not permitted as `num` parameter to `rem`." };
    }
    else if(std::isnan(r))
    {
      throw std::runtime_error{ "`##NaN` is not permitted as `div` parameter to `rem`." };
    }
    else if(std::isinf(r))
    {
      return NAN;
    }

    return std::fmod(l, r);
  }

  static object_ref rem(obj::ratio_data const &l, obj::ratio_data const &r)
  {
    if(r.numerator == 0)
    {
      throw std::runtime_error{ "Division by zero is not permitted." };
    }

    /* https://github.com/clojure/clojure/blob/clojure-1.12.5/src/jvm/clojure/lang/Numbers.java#L809 */
    auto const quot{ (l.numerator * r.denominator) / (l.denominator * r.numerator) };
    auto const numerator{ l.numerator * r.denominator - quot * r.numerator * l.denominator };
    auto const denominator{ l.denominator * r.denominator };

    if(numerator % denominator == 0)
    {
      return make_box<obj::big_integer>(numerator / denominator).erase();
    }

    return make_box<obj::ratio>(obj::ratio_data{ numerator, denominator }).erase();
  }

  object_ref rem(object_ref const l, object_ref const r)
  {
    return visit_number_like(
      [](auto const typed_l, auto const r_obj) -> object_ref {
        return visit_number_like(
          []<typename T>(auto const typed_r, T const &typed_l_data) -> object_ref {
            using LeftType = std::decay_t<T>;
            using RightType = std::decay_t<decltype(typed_r->data)>;

            constexpr bool is_float{ std::is_same_v<LeftType, f32> || std::is_same_v<LeftType, f64>
                                     || std::is_same_v<RightType, f32>
                                     || std::is_same_v<RightType, f64> };

            constexpr bool is_ratio{ std::is_same_v<LeftType, obj::ratio_data>
                                     || std::is_same_v<RightType, obj::ratio_data> };

            constexpr bool is_big_decimal{ std::is_same_v<LeftType, native_big_decimal>
                                           || std::is_same_v<RightType, native_big_decimal> };

            constexpr bool is_big_integer{ std::is_same_v<LeftType, native_big_integer>
                                           || std::is_same_v<RightType, native_big_integer> };

            if constexpr(is_float)
            {
              return make_box(rem(to_real(typed_l_data), to_real(typed_r->data))).erase();
            }
            else if constexpr(is_ratio)
            {
              if constexpr(std::is_same_v<LeftType, obj::ratio_data>
                           && std::is_same_v<RightType, obj::ratio_data>)
              {
                return rem(typed_l_data, typed_r->data);
              }
              else if constexpr(std::is_same_v<LeftType, obj::ratio_data>)
              {
                auto const r(
                  obj::ratio_data{ native_big_integer(typed_r->data), native_big_integer(1) });

                return rem(typed_l_data, r);
              }
              else
              {
                auto const l(
                  obj::ratio_data{ native_big_integer(typed_l_data), native_big_integer(1) });

                return rem(l, typed_r->data);
              }
            }
            else if constexpr(is_big_decimal)
            {
              if(typed_r->data == 0)
              {
                throw std::runtime_error{ "Division by zero is not permitted." };
              }

              auto const result{ boost::multiprecision::fmod(
                abs(native_big_decimal{ typed_l_data }),
                abs(native_big_decimal{ typed_r->data })) };

              /* boost::multiprecision::fmod doesn't account for negatives, so we need to do it manually */
              return make_box<obj::big_decimal>(typed_l_data < 0 ? -result : result).erase();
            }
            else if constexpr(is_big_integer)
            {
              if(typed_r->data == 0)
              {
                throw std::runtime_error{ "Division by zero is not permitted." };
              }

              return make_box(native_big_integer{ typed_l_data }
                              % native_big_integer{ typed_r->data })
                .erase();
            }
            else
            {
              if(typed_r->data == 0)
              {
                throw std::runtime_error{ "Division by zero is not permitted." };
              }
              /* Prevents a floating point exception num = -2147483648 and div = -1,
               * and for all div = -1, rem = 0.
               */
              else if(typed_r->data == -1)
              {
                return make_box(0).erase();
              }

              return make_box(typed_l_data % typed_r->data).erase();
            }
          },
          r_obj,
          typed_l->data);
      },
      l,
      r);
  }

  object_ref quot(object_ref const l, object_ref const r)
  {
    return visit_number_like(
      [](auto const typed_l, auto const r) -> object_ref {
        return visit_number_like(
          [](auto const typed_r, auto const &typed_l) -> object_ref {
            using LD = std::decay_t<decltype(typed_l)>;
            using RD = std::decay_t<decltype(typed_r->data)>;
            constexpr bool l_big{ std::is_same_v<LD, native_big_integer> };
            constexpr bool r_big{ std::is_same_v<RD, native_big_integer> };
            if constexpr((std::is_integral_v<LD> || l_big) && (std::is_integral_v<RD> || r_big))
            {
              if(typed_r->data == 0)
              {
                throw make_box("Division by zero is not permitted.").erase();
              }
              if constexpr(l_big || r_big)
              {
                return make_box(native_big_integer{ typed_l } / native_big_integer{ typed_r->data })
                  .erase();
              }
              else if(typed_r->data == -1)
              {
                return make_box(static_cast<i64>(0u - static_cast<u64>(typed_l))).erase();
              }
              else
              {
                return make_box(static_cast<i64>(typed_l) / static_cast<i64>(typed_r->data))
                  .erase();
              }
            }
            auto const typed_l_data{ to_real(typed_l) };
            auto const typed_r_data{ to_real(typed_r->data) };
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wfloat-equal"
            if(typed_r_data == 0ll)
            {
#pragma clang diagnostic pop
              throw make_box("Division by zero is not permitted.").erase();
            }
            else
            {
              return make_box(static_cast<i64>(typed_l_data / typed_r_data)).erase();
            }
          },
          r,
          typed_l->data);
      },
      l,
      r);
  }

  /* The unchecked ops follow clojure.lang.Numbers: fixed integers wrap at 64 bits (computed
   * through u64, since signed overflow is UB), everything else uses the ordinary op. */
  object_ref unchecked_inc(object_ref const l)
  {
    if(is_integer(l))
    {
      return make_box(static_cast<i64>(static_cast<u64>(to_i64(l)) + 1u));
    }
    return add(l, 1ll);
  }

  object_ref unchecked_dec(object_ref const l)
  {
    if(is_integer(l))
    {
      return make_box(static_cast<i64>(static_cast<u64>(to_i64(l)) - 1u));
    }
    return sub(l, 1ll);
  }

  object_ref unchecked_negate(object_ref const l)
  {
    if(is_integer(l))
    {
      return make_box(static_cast<i64>(0u - static_cast<u64>(to_i64(l))));
    }
    return mul(l, -1ll);
  }

  object_ref unchecked_add(object_ref const l, object_ref const r)
  {
    if(is_integer(l) && is_integer(r))
    {
      return make_box(static_cast<i64>(static_cast<u64>(to_i64(l)) + static_cast<u64>(to_i64(r))));
    }
    return add(l, r);
  }

  object_ref unchecked_sub(object_ref const l, object_ref const r)
  {
    if(is_integer(l) && is_integer(r))
    {
      return make_box(static_cast<i64>(static_cast<u64>(to_i64(l)) - static_cast<u64>(to_i64(r))));
    }
    return sub(l, r);
  }

  object_ref unchecked_mul(object_ref const l, object_ref const r)
  {
    if(is_integer(l) && is_integer(r))
    {
      return make_box(static_cast<i64>(static_cast<u64>(to_i64(l)) * static_cast<u64>(to_i64(r))));
    }
    return mul(l, r);
  }

  /* RT.intCast(Object): truncate, then throw when outside the int range. */
  static i32 int_arg(object_ref const o)
  {
    auto const l{ is_real(o) ? unchecked_long(o) : to_int(o) };
    if(l < std::numeric_limits<i32>::min() || l > std::numeric_limits<i32>::max())
    {
      throw std::runtime_error{ util::format("Value out of range for int: {}", o.to_code_string()) };
    }
    return static_cast<i32>(l);
  }

  i64 unchecked_int_inc(object_ref const l)
  {
    return static_cast<i32>(static_cast<u32>(int_arg(l)) + 1u);
  }

  i64 unchecked_int_dec(object_ref const l)
  {
    return static_cast<i32>(static_cast<u32>(int_arg(l)) - 1u);
  }

  i64 unchecked_int_negate(object_ref const l)
  {
    return static_cast<i32>(0u - static_cast<u32>(int_arg(l)));
  }

  i64 unchecked_int_add(object_ref const l, object_ref const r)
  {
    return static_cast<i32>(static_cast<u32>(int_arg(l)) + static_cast<u32>(int_arg(r)));
  }

  i64 unchecked_int_sub(object_ref const l, object_ref const r)
  {
    return static_cast<i32>(static_cast<u32>(int_arg(l)) - static_cast<u32>(int_arg(r)));
  }

  i64 unchecked_int_mul(object_ref const l, object_ref const r)
  {
    return static_cast<i32>(static_cast<u32>(int_arg(l)) * static_cast<u32>(int_arg(r)));
  }

  i64 unchecked_int_div(object_ref const l, object_ref const r)
  {
    i64 const d{ int_arg(r) };
    if(d == 0)
    {
      throw std::runtime_error{ "Division by zero is not permitted." };
    }
    return static_cast<i32>(int_arg(l) / d);
  }

  i64 unchecked_int_rem(object_ref const l, object_ref const r)
  {
    i64 const d{ int_arg(r) };
    if(d == 0)
    {
      throw std::runtime_error{ "Division by zero is not permitted." };
    }
    return static_cast<i32>(int_arg(l) % d);
  }

  /* Number.longValue(): integral values keep their low 64 bits, reals truncate and saturate. */
  i64 unchecked_long(object_ref const o)
  {
    return visit_number_like(
      [](auto const typed_o) -> i64 {
        using T = typename decltype(typed_o)::value_type;

        if constexpr(jtl::is_any_same<T, obj::integer, obj::small_integer>)
        {
          return typed_o->data;
        }
        else if constexpr(jtl::is_any_same<T, obj::real, obj::small_real>)
        {
          if(std::isnan(typed_o->data))
          {
            return 0;
          }
          if(typed_o->data >= 0x1p63)
          {
            return std::numeric_limits<i64>::max();
          }
          return typed_o->data < -0x1p63 ? std::numeric_limits<i64>::min()
                                         : static_cast<i64>(typed_o->data);
        }
        else
        {
          native_big_integer v;
          if constexpr(jtl::is_same<T, obj::big_integer>)
          {
            v = typed_o->data;
          }
          else if constexpr(jtl::is_same<T, obj::ratio>)
          {
            v = typed_o->data.numerator / typed_o->data.denominator;
          }
          else
          {
            v = typed_o->data.template convert_to<native_big_integer>();
          }
          native_big_integer const m{ native_big_integer{ 1 } << 64 };
          v %= m;
          if(v < 0)
          {
            v += m;
          }
          return static_cast<i64>(v.template convert_to<u64>());
        }
      },
      [=]() -> i64 { return to_int(o); },
      o);
  }

  /* Number.intValue(): like longValue, but reals saturate at the int range. */
  i64 unchecked_int(object_ref const o)
  {
    if(is_real(o))
    {
      auto const d{ to_f64(o) };
      return std::isnan(d) ? 0 : static_cast<i32>(std::clamp(d, -0x1p31, 0x1p31 - 1));
    }
    return static_cast<i32>(unchecked_long(o));
  }

  i64 unchecked_short(object_ref const o)
  {
    return static_cast<i16>(unchecked_int(o));
  }

  i64 unchecked_byte(object_ref const o)
  {
    return static_cast<i8>(unchecked_int(o));
  }

  obj::character_ref unchecked_char(object_ref const o)
  {
    if(o.get_type() == object_type::character)
    {
      return expect_object<obj::character>(o);
    }
    return make_box<obj::character>(static_cast<i64>(static_cast<u16>(unchecked_long(o))));
  }

  f64 unchecked_double(object_ref const o)
  {
    return to_real(o);
  }

  f64 unchecked_float(object_ref const o)
  {
    return static_cast<f32>(to_real(o));
  }

  object_ref promoting_inc(object_ref const l)
  {
    return visit_number_like(
      [](auto const typed_l) -> object_ref {
        using T = typename decltype(typed_l)::value_type;

        if constexpr(jtl::is_any_same<T, obj::integer, obj::small_integer>)
        {
          i64 res{};

          if(__builtin_add_overflow(typed_l->data, 1ll, &res))
          {
            native_big_integer const v{ typed_l->data };
            return make_box<obj::big_integer>(v + 1ll);
          }

          return make_box(res);
        }
        else
        {
          return make_box(typed_l->data + 1ll);
        }
      },
      l);
  }

  object_ref promoting_dec(object_ref const l)
  {
    return visit_number_like(
      [](auto const typed_l) -> object_ref {
        using T = typename decltype(typed_l)::value_type;

        if constexpr(jtl::is_any_same<T, obj::integer, obj::small_integer>)
        {
          i64 res{};

          if(__builtin_sub_overflow(typed_l->data, 1ll, &res))
          {
            native_big_integer const v{ typed_l->data };
            return make_box<obj::big_integer>(v - 1ll);
          }

          return make_box(res);
        }
        else
        {
          return make_box(typed_l->data - 1ll);
        }
      },
      l);
  }

  bool is_zero(object_ref const l)
  {
    return visit_number_like(
      [](auto const typed_l) -> bool {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wfloat-equal"
        {
          return typed_l->data == 0ll;
        }
#pragma clang diagnostic pop
      },
      l);
  }

  bool is_pos(object_ref const l)
  {
    return visit_number_like(
      [](auto const typed_l) -> bool {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wfloat-equal"
        {
          return 0ll < typed_l->data;
        }
#pragma clang diagnostic pop
      },
      l);
  }

  bool is_neg(object_ref const l)
  {
    return visit_number_like(
      [](auto const typed_l) -> bool {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wfloat-equal"
        {
          return typed_l->data < 0ll;
        }
#pragma clang diagnostic pop
      },
      l);
  }

  bool is_even(object_ref const l)
  {
    if(l.get_type() == object_type::big_integer)
    {
      return expect_object<obj::big_integer>(l)->data % 2 == 0;
    }

    return to_i64(l) % 2 == 0;
  }

  bool is_odd(object_ref const l)
  {
    if(l.get_type() == object_type::big_integer)
    {
      return expect_object<obj::big_integer>(l)->data % 2 != 0;
    }

    return to_i64(l) % 2 != 0;
  }

  bool is_equiv(object_ref const l, object_ref const r)
  {
    return visit_number_like(
      [](auto const typed_l, object_ref const r) -> bool {
        return visit_number_like(
          [](auto const typed_r, auto const &typed_l) -> bool {
            auto const data_l{ to_real(typed_l) };
            auto const data_r{ to_real(typed_r->data) };

            using C
              = std::common_type_t<jtl::decay_t<decltype(data_l)>, jtl::decay_t<decltype(data_r)>>;
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wfloat-equal"
            return static_cast<C>(data_l) == static_cast<C>(data_r);
#pragma clang diagnostic pop
          },
          r,
          typed_l->data);
      },
      l,
      r);
  }

  i64 bit_not(object_ref const l)
  {
    auto const l_data{ to_i64(l) };
    return ~l_data;
  }

  i64 bit_and(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data & r_data;
  }

  i64 bit_or(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data | r_data;
  }

  i64 bit_xor(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data ^ r_data;
  }

  i64 bit_and_not(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data & (~r_data);
  }

  i64 bit_clear(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data & ~(static_cast<i64>(1) << r_data);
  }

  i64 bit_set(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data | (static_cast<i64>(1) << r_data);
  }

  i64 bit_flip(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data ^ (static_cast<i64>(1) << r_data);
  }

  bool bit_test(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return (l_data >> r_data) & static_cast<i64>(1);
  }

  i64 bit_shift_left(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data << r_data;
  }

  i64 bit_shift_right(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return l_data >> r_data;
  }

  i64 bit_unsigned_shift_right(object_ref const l, object_ref const r)
  {
    auto const l_data{ to_i64(l) };
    auto const r_data{ to_i64(r) };

    return static_cast<i64>(static_cast<u64>(l_data) >> static_cast<u64>(r_data));
  }

  f64 rand()
  {
    static std::random_device dev;
    static std::mt19937 gen{ dev() };
    static std::uniform_real_distribution<f64> dis(0.0, 1.0);
    return dis(gen);
  }

  native_big_integer numerator(object_ref const o)
  {
    return try_object<obj::ratio>(o)->data.numerator;
  }

  native_big_integer denominator(object_ref const o)
  {
    return try_object<obj::ratio>(o)->data.denominator;
  }

  bool is_number(object_ref const o)
  {
    return visit_number_like([=](auto const) -> bool { return true; },
                             [=]() -> bool { return false; },
                             o);
  }

  object_ref number(object_ref const o)
  {
    return visit_number_like([](auto const typed_l) -> object_ref { return typed_l; }, o);
  }

  bool is_integer(object_ref const o)
  {
    return detail::is_tagged_small_int(o.raw()) || o.get_type() == object_type::integer;
  }

  bool is_integral(object_ref const o)
  {
    return is_integer(o) || is_big_integer(o);
  }

  bool is_real(object_ref const o)
  {
    return detail::is_tagged_small_real(o.raw()) || o.get_type() == object_type::real;
  }

  bool is_ratio(object_ref const o)
  {
    return o.get_type() == object_type::ratio;
  }

  bool is_boolean(object_ref const o)
  {
    return o.get_type() == object_type::boolean;
  }

  bool is_nan(object_ref const o)
  {
    return visit_number_like(
      [=](auto const typed_o) -> bool {
        using T = typename jtl::decay_t<decltype(typed_o)>::value_type;

        if constexpr(jtl::is_any_same<T, obj::real, obj::small_real>)
        {
          return std::isnan(typed_o->data);
        }
        else
        {
          return false;
        }
      },
      o);
  }

  bool is_infinite(object_ref const o)
  {
    return visit_number_like(
      [=](auto const typed_o) -> bool {
        using T = typename jtl::decay_t<decltype(typed_o)>::value_type;

        if constexpr(jtl::is_any_same<T, obj::real, obj::small_real>)
        {
          return std::isinf(typed_o->data);
        }
        else
        {
          return false;
        }
      },
      o);
  }

  /* TODO: Rename these to match the type name. */
  object_ref parse_long(object_ref const o)
  {
    auto const typed_o{ dyn_cast<obj::persistent_string>(o) };
    if(typed_o.is_some())
    {
      auto const str_size{ static_cast<size_t>(typed_o->data.size()) };
      size_t parsed_upto{};
      i64 parsed_long{};

      try
      {
        parsed_long = std::stoll(typed_o->data, &parsed_upto);
      }
      catch(...)
      {
        return jank_nil;
      }

      if(parsed_upto != str_size)
      {
        return jank_nil;
      }

      return make_box(parsed_long);
    }
    else
    {
      throw make_box(
        util::format("The `parse-long` function expects a `persistent_string`, not a `{}`.",
                     object_type_str(o.get_type())))
        .erase();
    }
  }

  object_ref parse_double(object_ref const o)
  {
    auto const typed_o{ dyn_cast<obj::persistent_string>(o) };
    if(typed_o.is_some())
    {
      auto const str_size{ static_cast<size_t>(typed_o->data.size()) };
      size_t parsed_upto{};
      f64 parsed_double{};

      try
      {
        parsed_double = std::stod(typed_o->data, &parsed_upto);
      }
      catch(...)
      {
        return jank_nil;
      }

      if(parsed_upto != str_size)
      {
        return jank_nil;
      }

      return make_box(parsed_double);
    }
    else
    {
      throw make_box(
        util::format("The `parse-double` function expects a `persistent_string`, not a `{}`.",
                     object_type_str(o.get_type())))
        .erase();
    }
  }

  bool is_big_integer(object_ref const o)
  {
    return o.get_type() == object_type::big_integer;
  }

  obj::big_integer_ref to_big_integer(object_ref const o)
  {
    /* TODO: Port visit_object: Not all types. */
    return visit_object(
      [&](auto const typed_o) -> obj::big_integer_ref {
        using T = typename decltype(typed_o)::value_type;

        if constexpr(std::same_as<T, obj::big_integer>)
        {
          return typed_o;
        }
        else if constexpr(jtl::is_any_same<T,
                                           obj::integer,
                                           obj::small_integer,
                                           obj::persistent_string>)
        {
          return make_box<obj::big_integer>(typed_o->data);
        }
        else if constexpr(jtl::is_any_same<T, obj::real, obj::small_real, obj::big_decimal>)
        {
          auto const d{ native_big_decimal(typed_o->data) };
          return make_box<obj::big_integer>(d.convert_to<native_big_integer>());
        }
        else if constexpr(jtl::is_same<T, obj::ratio>)
        {
          return make_box<obj::big_integer>(typed_o->to_integer());
        }
        else
        {
          throw make_box(
            util::format("The `to-big-integer` function expects a numeric value, not a `{}`.",
                         object_type_str(o.get_type())))
            .erase();
        }
      },
      o);
  }

  bool is_big_decimal(object_ref const o)
  {
    return o.get_type() == object_type::big_decimal;
  }

  obj::big_decimal_ref to_big_decimal(object_ref const o)
  {
    /* TODO: Port visit_object: Not all types. */
    return visit_object(
      [&](auto const typed_o) -> obj::big_decimal_ref {
        using T = typename jtl::decay_t<decltype(typed_o)>::value_type;

        if constexpr(jtl::is_any_same<T, obj::integer, obj::small_integer>)
        {
          return make_box<obj::big_decimal>(typed_o->to_real());
        }
        else if constexpr(jtl::is_any_same<T, obj::real, obj::small_real>)
        {
          if(std::isnan(typed_o->data))
          {
            throw make_box("`##NaN` cannot be converted to a `big_decimal`.").erase();
          }

          if(std::isinf(typed_o->data))
          {
            throw make_box("`##Inf` cannot be converted to a `big_decimal`.").erase();
          }

          return make_box<obj::big_decimal>(typed_o->data);
        }
        else if constexpr(jtl::is_any_same<T,
                                           obj::big_integer,
                                           obj::small_real,
                                           obj::ratio,
                                           obj::persistent_string>)
        {
          return make_box<obj::big_decimal>(typed_o->data);
        }
        else if constexpr(std::same_as<T, obj::big_decimal>)
        {
          return typed_o;
        }
        else
        {
          throw make_box(
            util::format("The `to-big-decimal` function expects a numeric value, not a `{}`.",
                         object_type_str(o.get_type())))
            .erase();
        }
      },
      o);
  }
}
