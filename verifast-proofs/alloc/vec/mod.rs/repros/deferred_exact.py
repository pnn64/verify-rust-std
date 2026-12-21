"""Track exact values through the same safe caller sequence as the slot proof."""
import re
from textwrap import dedent, indent

import check as c
from functional import GHOST
from indexed import change, section


def add_exact(module, vec, covariant):
    # All executable lines come from the already staged client. Reuse
    # the exact push contract for both forwarders and the round-trip
    # proof for the replacement, pop and unwind branches.
    trip = (c.HERE / "round_trip.rs").read_text()
    spec = section(trip, "/*@\nreq thread_token", "}\n@*/")
    push = section(vec, "    pub fn push_within_capacity", "    safety_proof {")
    push = dedent(section(push, "    /*@\n    req ", "    /*@\n    safety_proof {").rsplit("    /*@", 1)[0]).strip()
    push = push.replace("self", "x").replace("struct_Vec_padding", "vec::struct_Vec_padding")
    call = section(trip, "            //@ let t = currentThread;", "            //@ foreach_append(xs, [next]);")
    call = re.sub(r"\bslot\b", "ptr", call)
    call = call.replace("saved_vec", "round_trip::saved_vec").replace("tracked_slot", "round_trip::tracked_slot")
    pop = section(trip, "            //@ assert *x |-> ?final_vec;", "            //@ take_prefix(xs, [next]);")
    pop = pop.replace("Vec(t,", "Vec(currentThread,").replace("take_prefix(", "round_trip::take_prefix(").replace("next", "replacement")
    receive = section(spec, "/*@\nreq thread_token", ";\n@*/") + """
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& w.buf == v.buf &*&
    result.original == value &*& <T>.own(currentThread, value) &*&
    if n == cap {
        w == v &*& Vec(currentThread, w, id, p, cap, n) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
        array_at_lft_(id.lft, p + n, 0, spare) &*&
        result.popped == Option::Some(replacement) &*& <T>.own(currentThread, replacement)
    } else {
        n < cap &*& Vec(currentThread, w, id, p, cap, n + 1) &*&
        array_at_lft(id.lft, p, n + 1, append(xs, [replacement])) &*&
        foreach(append(xs, [replacement]), own(currentThread)) &*&
        array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), tail(spare)) &*&
        result.popped == Option::None
    };
@*/
""" + section(push, "/*@\non_unwind_ens", ";\n@*/")

    def copy(name, contract, inner):
        original = section(module, "fn " + name + "<", "\n@*/\n{")
        signature = original.split("\n/*@")[0]
        body = module.split(original, 1)[1].split("\n}", 1)[0] + "\n}"
        body = re.sub(r"^ *(?://.*)?\n", "", GHOST.sub("", body), flags=re.M)
        body = "\n" + body
        signature = change(signature, "fn " + name, "fn exact_" + name)
        if name != "resume_loan":
            signature = "unsafe " + signature
        if covariant and name != "pass_child":
            contract = re.sub(r"\bx\b", "view.ptr", contract)
        if inner and inner != "pass_child":
            op = section(body, inner + "(", ")")
            body = change(body, op, "unsafe { exact_" + op + " }")
        elif inner == "pass_child":
            body = change(body, "pass_child(", "exact_pass_child(")
        if name == "acquire":
            body = change(body, "x.deferred_push(value)", "x.vf_push_within_capacity(value)")
        if name == "receive":
            use = re.sub(r"\bx\b", "view.ptr", call) if covariant else call
            body = change(body, "                let original = core::mem::replace(ptr, replacement);", indent(use, "    "))
        if name == "resume_loan":
            statement = section(body, "            let popped =", ";")
            body = change(body, statement, """            //@ close <std::option::Option<T>>.own(currentThread, response.popped);
            //@ close <returned::Returned<T, std::option::Option<T>>>.own(currentThread, response);
""" + statement + """
            //@ open <returned::Returned<T, std::option::Option<T>>>.own(currentThread, response);
""" + pop)
        return signature + "\n" + contract + "\n{" + body + "\n"

    wrapped = change(push, "result == Result::Ok(p + n)",
                     "result == Result::Ok(Slot::<'a, T, A> { ptr: p + n })")
    output = [copy("acquire", wrapped, None), copy("issue", push, "acquire"),
              copy("receive", receive, "issue")]
    if covariant:
        output.append(copy("pass_child", receive, "receive"))
        spec = change(spec, "    let t = _t;", "    open <Loan<'a, T, A>>.own(_t, view);\n    let t = _t;")
        spec = change(spec, "    open <vec::Vec<T, A>>.own(t, ?init);", "    assert Vec(t, ?init, _, _, _, _);")
        spec = re.sub(r"^.*(?:<vec::Vec<T, A>>\.own|open_points_to\(|close_points_to\().*\n", "", spec, flags=re.M)
        spec = spec.replace("Vec_full_borrow_content", "contents")
    output.append(copy("resume_loan", spec, "pass_child" if covariant else "receive"))
    return module + "\n" + "\n".join(output)
