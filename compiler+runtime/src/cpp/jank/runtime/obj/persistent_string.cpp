#include <jtl/utf8.hpp>

#include <jank/runtime/obj/persistent_string.hpp>
#include <jank/runtime/obj/persistent_string_sequence.hpp>
#include <jank/runtime/rtti.hpp>
#include <jank/runtime/core/make_box.hpp>
#include <jank/runtime/core/to_string.hpp>
#include <jank/runtime/core/math.hpp>
#include <jank/util/escape.hpp>
#include <jank/util/fmt.hpp>

namespace jank::runtime::obj
{
  GC_word persistent_string::gc_descriptor{};

  persistent_string::persistent_string()
    : object{ obj_type, obj_behaviors }
  {
  }

  persistent_string::persistent_string(jtl::immutable_string const &d)
    : object{ obj_type, obj_behaviors }
    , data{ d }
    , length{ jtl::code_point_count(data, data.size()) }
  {
  }

  persistent_string::persistent_string(jtl::immutable_string &&d)
    : object{ obj_type, obj_behaviors }
    , data{ std::move(d) }
    , length{ jtl::code_point_count(data, data.size()) }
  {
  }

  bool persistent_string::equal(object const &o) const
  {
    if(o.type != object_type::persistent_string)
    {
      return false;
    }

    auto const s(expect_object<persistent_string>(runtime::detail::untagged(&o)));
    return data == s->data;
  }

  jtl::immutable_string persistent_string::to_string() const
  {
    return data;
  }

  void persistent_string::to_string(jtl::string_builder &buff) const
  {
    buff(data);
  }

  jtl::immutable_string persistent_string::to_code_string() const
  {
    jtl::string_builder sb;
    return sb('"')(util::escape(data))('"').release();
  }

  uhash persistent_string::to_hash() const
  {
    return data.to_hash();
  }

  i64 persistent_string::compare(object const &o) const
  {
    return compare(*try_object<persistent_string>(runtime::detail::untagged(&o)));
  }

  i64 persistent_string::compare(persistent_string const &s) const
  {
    return data.compare(s.data);
  }

  object_ref persistent_string::get(object_ref const key) const
  {
    return get(key, {});
  }

  object_ref persistent_string::get(object_ref const key, object_ref const fallback) const
  {
    if(is_integral(key))
    {
      auto const i(to_i64(key));
      if(i < 0 || length <= static_cast<usize>(i))
      {
        return fallback;
      }
      auto const b(byte_offset(i));
      return make_box<character>(data.substr(b, jtl::next_char_size(data, b)));
    }
    else
    {
      return fallback;
    }
  }

  bool persistent_string::contains(object_ref const key) const
  {
    if(is_integral(key))
    {
      auto const i(to_i64(key));
      return 0 <= i && static_cast<usize>(i) < length;
    }
    throw std::runtime_error{ util::format(
      "The `contains?` operation on a `persistent_string` requires an integer index, not a `{}`.",
      object_type_str(key.get_type())) };
  }

  object_ref persistent_string::nth(object_ref const index) const
  {
    if(is_integral(index))
    {
      auto const i(to_i64(index));
      if(i < 0 || length <= static_cast<usize>(i))
      {
        throw std::runtime_error{
          util::format("The index `{}` is out of bounds for this `persistent_string`.", i)
        };
      }
      return get(index);
    }
    else
    {
      throw std::runtime_error{ util::format(
        "The `nth` operation on a `persistent_string` requires an integer index, not a `{}`.",
        object_type_str(index.get_type())) };
    }
  }

  object_ref persistent_string::nth(object_ref const index, object_ref const fallback) const
  {
    return get(index, fallback);
  }

  jtl::string_result<persistent_string_ref> persistent_string::substring(i64 start) const
  {
    return substring(start, static_cast<i64>(length));
  }

  jtl::string_result<persistent_string_ref>
  persistent_string::substring(i64 const start, i64 const end) const
  {
    if(start < 0)
    {
      return err(util::format("start index {} is less than 0", start));
    }
    if(end < start)
    {
      return err(util::format("end index {} is less than start {}", end, start));
    }
    else if(static_cast<usize>(end) > length)
    {
      return err(util::format("end index {} out of bounds for length {}", end, length));
    }

    auto const b(byte_offset(start));
    return ok(make_box(data.substr(b, byte_offset(end) - b)));
  }

  i64 persistent_string::first_index_of(object_ref const m) const
  {
    auto const s(m.to_string());
    auto const found(data.find(s));
    if(found == jtl::immutable_string::npos)
    {
      return -1;
    }
    return static_cast<i64>(jtl::code_point_count(data, found));
  }

  i64 persistent_string::last_index_of(object_ref const m) const
  {
    auto const s(m.to_string());
    auto const found(data.rfind(s));
    if(found == jtl::immutable_string::npos)
    {
      return -1;
    }
    return static_cast<i64>(jtl::code_point_count(data, found));
  }

  usize persistent_string::count() const
  {
    return length;
  }

  usize persistent_string::byte_offset(i64 const code_point) const
  {
    return length == data.size() ? code_point : jtl::code_point_offset(data, code_point);
  }

  object_ref persistent_string::seq() const
  {
    return fresh_seq();
  }

  object_ref persistent_string::fresh_seq() const
  {
    if(data.empty())
    {
      return {};
    }
    return make_box<persistent_string_sequence>(runtime::detail::untagged(this));
  }
}
