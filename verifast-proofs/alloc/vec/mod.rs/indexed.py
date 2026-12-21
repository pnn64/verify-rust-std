"""Recheck the public Vec methods with an explicit lifetime for the allocator.

The second declaration exists only in temporary proof crates. Keep the
functional contracts and Rust bodies, then compare both forms of printed MIR.
"""
from pathlib import Path
import re

from functional import GHOST
from guarded import SLOT_CONDITION


METHOD = "indexed::Vec::<'r, T, A>::"
INCLUSION = "lifetime_inclusion('r, lft_of_type::<A>()) == true"
DERIVE = "lifetime_inclusion_trans('a, 'r, lft_of_type::<A>());"


def change(code, old, new):
    if code.count(old) != 1:
        raise SystemExit("Review indexed Vec near " + old)
    return code.replace(old, new)


def section(code, first, last):
    start = code.index(first)
    return code[start:code.index(last, start) + len(last)]


def bind_index(code):
    # VeriFast defaults omitted lifetime parameters on generic calls to
    # 'static. Name the receiver type's index on both predicates and lemmas.
    code = re.sub(r"\b(Vec(?:_\w+)?|restore_header|finish_receiver|lend_slot|init_ref_Vec|saved_vec)(::)?<T, A>",
                  r"\1\2<'r, T, A>", code)
    code = re.sub(r"\b(Vec_inv2?|Vec_send_|restore_header|finish_receiver|lend_slot)\(",
                  r"\1::<'r, T, A>(", code)
    return code.replace("pred<T, A> <Vec", "pred<'r, T, A> <Vec")


def method(source, name, bound):
    const = "" if name in ("pop", "push_within_capacity") else "const "
    head = "    pub " + const + "fn " + name
    start, = (m.start() for m in re.finditer("^" + head + r"\b", source, re.M))
    end = start + re.search(r"^    }$(?!\n    @)", source[start:], re.M).end()
    original = source[start:end]
    code = bind_index(original)
    if name == "push_within_capacity":
        code = change(code, bound, DERIVE)
        code = change(code, "// Rust implied bound for &'a mut Vec<'r, T, A>, checked by rustc (see README).",
                      "// The receiver gives 'r: 'a. Ownership gives A: 'r.")
    # The final argument is the accessor's elided borrow. Its functional
    # contract uses points-to permissions and is independent of that argument.
    code = re.sub(r"self\.(as_ptr|as_mut_ptr|capacity|len)\(", r"self.\1/*@::<'r, T, A, 'r>@*/(", code)
    if GHOST.sub("", original) != GHOST.sub("", code):
        raise SystemExit("Indexed Vec changed executable code in " + name)
    return code


def add_index(tree, here, names, bound):
    source = (here / "verified/vec/mod.rs").read_text()
    decl = section(source, "pub struct Vec<T,", "    leak Vec_share::<T, A>(k, t, p);\n}\n\n@*/")
    decl = change(decl, "pub struct Vec<T,", "pub struct Vec<'r, T,")
    decl = change(decl, "    len: usize,\n}", "    len: usize,\n    marker: PhantomData<fn(&'r A) -> &'r A>,\n}")
    decl = bind_index(decl)
    decl = change(decl, ".own(t, v) =\n", ".own(t, v) =\n    " + INCLUSION + " &*&\n")
    # Keep the same fact for the inverse of the slot loan.
    decl = change(decl, "    req " + SLOT_CONDITION, "    req " + INCLUSION + " &*&\n        " + SLOT_CONDITION)

    # The same destructor remains present for rustc's cleanup paths.
    drop = section(source, "const unsafe impl<#[may_dangle] T:", "\n}")
    drop = change(drop, "impl<#[may_dangle]", "impl<'r, #[may_dangle]")
    drop = change(drop, "for Vec<T, A>", "for Vec<'r, T, A>")
    methods = "\n\n".join(method(source, name, bound) for name in names)
    proof = (here / "index.rs").read_text()
    proof = change(proof, "// VECTOR", decl)
    proof = change(proof, "// METHODS", methods)
    proof = change(proof, "// DROP", drop)

    # Check that the input to the witness is precisely ordinary ownership.
    body = section(source, "pred<T, A> <Vec<T, A>>.own(t, v) =", ";").split(" =")[1]
    expected = body.replace("    Vec(t,", "    vec::Vec(t,")
    if section(proof, "pred ordinary<T, A>", ";").split(" =")[1] != expected:
        raise SystemExit("Indexed witness does not start with the ordinary Vec resources")

    client = bind_index((here / "round_trip.rs").read_text())
    client = change(client, "round_trip<'a, T, A:", "round_trip<'a, 'r, T, A:")
    client = re.sub(r"\bvec::", "indexed::", client)
    for name in ("push_within_capacity", "pop"):
        client = change(client, "x." + name + "(", "x." + name + "/*@::<'r, T, A, 'a>@*/(")

    root = Path(tree)
    # Share the already checked scalar helper with the sibling module.
    path = root / "vec/mod.rs"
    signature = "const fn max_slice_len__VeriFast_wrapper"
    path.write_text(change(path.read_text(), signature, "pub(crate) " + signature))
    (root / "indexed.rs").write_text(proof)
    (root / "indexed_client.rs").write_text(client)
    with (root / "lib.rs").open("a") as out:
        out.write("\nmod indexed;\nmod indexed_client;\n")


def compare_mir(code, names):
    # Allow just module names, the impl source span and the extra region.
    def normalize(block):
        block = re.sub(r"^fn (vec|indexed)::<impl at [^>\n]+>::", "fn ", block)
        return (block.replace("indexed::Vec<'_, ", "vec::Vec<")
                .replace("indexed::Vec::<'_, ", "vec::Vec::<")
                .replace("fn indexed_client::round_trip(", "fn round_trip::round_trip("))

    def bodies(module, name):
        if name == "round_trip":
            prefix = "round_trip" if module == "vec" else "indexed_client"
            pattern = rf"^fn {prefix}::round_trip\("
        else:
            pattern = rf"^fn {module}::<impl at [^>\n]+>::{name}\(_1: &(?:mut )?{module}::Vec<"
        return [normalize(m) for m in re.findall(pattern + r".*?^}", code, re.M | re.S)]

    for name in (*names, "round_trip"):
        original = bodies("vec", name)
        expected = 1 if name in ("push_within_capacity", "pop", "round_trip") else 2
        if len(original) != expected or original != bodies("indexed", name):
            raise SystemExit("MIR mismatch for indexed " + name)
