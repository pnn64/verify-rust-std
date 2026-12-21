"""Audit the entire inlined panic=unwind control flow of both generic Vec methods.

The pinned pretty printer is part of this test. Any new block, operation,
call or edge requires review. The expectations cover both overflow modes.
They are never passed to VeriFast as facts.
"""

import difflib
from pathlib import Path
import re
import shutil
import sys

from functional import GHOST
from indexed import change, section

LEN = "((*_1).1: usize)"
INNER = "(((*_1).0: raw_vec::RawVec<T, A>).0: raw_vec::RawVecInner<A>)"
SIZE = "const <T as core::mem::SizedTypeProperties>::SIZE"
MAX = "const <T as core::mem::SizedTypeProperties>::MAX_SLICE_LEN"
CAPACITY = f"""
    bbZst: {{
        _cap = const usize::MAX;
        goto -> bbCompare;
    }}
    bbStored: {{
        _raw_cap = copy ({INNER}.1: core::num::niche_types::UsizeNoHighBit);
        _cap = copy _raw_cap as usize (Transmute);
        goto -> bbCompare;
    }}
"""


def arithmetic(op, checked):
    args = f"copy {LEN}, const 1_usize"
    if not checked:
        return f"{LEN} = {op}({args});"
    symbol = "+" if op == "Add" else "-"
    return f"""
        _pair = {op}WithOverflow({args});
        assert(!move (_pair.1: bool), "attempt to compute `{{}} {symbol} {{}}`, which would overflow", {args}) -> [success: bbUpdate, unwind continue];
    }}
    bbUpdate: {{
        {LEN} = move (_pair.0: usize);
    """


def push(checked):
    return f"""
    bb0: {{
        _n = copy {LEN};
        switchInt({SIZE}) -> [0: bbZst, otherwise: bbStored];
    }}
    bbFull: {{
        _0 = Result::<&mut T, T>::Err(copy _2);
        goto -> bbReturn;
    }}
    bbSpare: {{
        _ptr = copy ({INNER}.0: core::ptr::NonNull<u8>);
        _base = copy _ptr as *mut T (Transmute);
        _index = copy {LEN};
        _slot = Offset(copy _base, copy _index);
        (*_slot) = copy _2;
        {arithmetic("Add", checked)}
        _ref = &mut (*_slot);
        _0 = Result::<&mut T, T>::Ok(copy _ref);
        goto -> bbReturn;
    }}
    bbReturn: {{
        return;
    }}
    bbCompare: {{
        _full = Eq(move _n, move _cap);
        switchInt(move _full) -> [0: bbSpare, otherwise: bbFull];
    }}
    {CAPACITY}
    """


def pop(checked, annotated):
    # The annotated code names new_len and last. Rustc prints copies
    # instead of moves for these two final uses. Check each form exactly.
    use = "copy" if annotated else "move"
    return f"""
    bb0: {{
        _n = copy {LEN};
        switchInt(copy _n) -> [0: bbEmpty, otherwise: bbNonempty];
    }}
    bbEmpty: {{
        _0 = Option::<T>::None;
        goto -> bbReturn;
    }}
    bbNonempty: {{
        {arithmetic("Sub", checked)}
        _new = copy {LEN};
        switchInt({SIZE}) -> [0: bbZst, otherwise: bbStored];
    }}
    bbReturn: {{
        return;
    }}
    bbCompare: {{
        _inside = Lt({use} _new, move _cap);
        switchInt(UbChecks) -> [0: bbRead, otherwise: bbCheck];
    }}
    {CAPACITY}
    bbCheck: {{
        _unit = assert_unchecked::precondition_check(copy _inside) -> [return: bbRead, unwind unreachable];
    }}
    bbRead: {{
        assume(copy _inside);
        _ptr = copy ({INNER}.0: core::ptr::NonNull<u8>);
        _base = copy _ptr as *const T (Transmute);
        _index = copy {LEN};
        _fits = Le(copy _index, {MAX});
        assume(move _fits);
        _slot = Offset(copy _base, copy _index);
        _last = copy (*_slot);
        _0 = Option::<T>::Some({use} _last);
        goto -> bbReturn;
    }}
    """


def canonical(blocks, is_push):
    # Preserve parameter identities, the result place and every equality
    # between uses of a local or a label. Ignore only numbering and indent.
    locals_ = {"_0": "_0", "_1": "_1"}
    if is_push:
        locals_["_2"] = "_2"
    labels = {"bb0": "bb0"}

    def number(m):
        key = m[0]
        if key.startswith("bb"):
            return labels.setdefault(key, f"bb{len(labels)}")
        return locals_.setdefault(key, f"_{len(locals_)}")

    text = re.sub(r"\b(?:_\w+|bb\w+)\b", number, blocks)
    return [s.strip() for s in text.splitlines() if s.strip()]


def compare(name, blocks, checked, annotated):
    is_push = name.endswith("push_within_capacity")
    template = push(checked) if is_push else pop(checked, annotated)
    expected, actual = canonical(template, is_push), canonical(blocks, is_push)
    if actual != expected:
        diff = "\n".join(difflib.unified_diff(expected, actual, "expected", "rustc", n=1, lineterm=""))
        raise ValueError(f"Review inlined {name}\n{diff[:1800]}")


def extract(code, name):
    pattern = rf"^fn vec::<impl at vec/mod.rs:[^\n>]+>::{name}\(_1: &mut Vec<T, A>[^\n]*\n(.*?)^\}}"
    (body,) = re.findall(pattern, code, re.S | re.M)
    match = re.search(r"^    bb\d+[\s:(]", body, re.M)
    if match is None:
        raise ValueError("No entry block for " + name)
    start = match.start()
    scopes, blocks = body[:start], body[start:]
    if scopes.count("(inlined NonNull::<u8>::cast::<T>)") != 1 or not blocks.startswith("    bb0:"):
        raise ValueError("Check NonNull::cast inlining and entry block for " + name)
    return blocks


def install(root):
    # Call the same lemma from both private covariant bodies. This addition
    # is local to the already staged unwind crate, with no executable changes.
    path = Path(root, "vec/mod.rs")
    src = path.read_text()
    marker = "        //@ Vec_inv();"
    if src.count(marker) != 2:
        raise ValueError("Review both method entry points")
    new = src.replace(marker, "        //@ inlined_limits(currentThread, v);\n" + marker)
    new += "\n" + Path(__file__).with_suffix(".rs").read_text()
    if GHOST.sub("", src).split() != GHOST.sub("", new).split():
        raise ValueError("MIR assertions changed executable Rust")
    path.write_text(new)


def check_calls(root, log):
    names = ["push_within_capacity", "pop"]
    path = Path(root, "vec/mod.rs")
    calls = [i for i, line in enumerate(path.read_text().splitlines(), 1) if "//@ inlined_limits(" in line]
    if len(calls) != 2:
        raise ValueError("Expected one bounds proof per target")
    for name, line in zip(names, calls):
        fn = "vec::Vec::<T, A>::vf_" + name
        body = log.partition(f"Verifying function '{fn}'")[2].split("Verifying function '", 1)[0]
        if f"{path}({line},13-27): Verifying call" not in body:
            raise ValueError("Bounds proof missing in " + fn)
    print("Both covariant bodies called the inlined MIR bounds proof")


def compile_mir(run, tree, checked):
    flag = "yes" if checked else "no"
    args = [
        "rustc",
        "+nightly-2026-09-25",
        "--edition",
        "2024",
        "-Awarnings",
        "-C",
        "panic=unwind",
        "-C",
        "overflow-checks=" + flag,
        "-Zmir-opt-level=2",
        "-Zinline-mir=yes",
        "-Zinline-mir-threshold=1000",
        "--crate-type=lib",
        "--emit=mir",
    ]
    # Each invocation writes outside its input tree. These run concurrently.
    output = Path(f"{tree}-{flag}.mir").resolve()
    run(f"Inlined MIR {tree} overflow={flag}", [*args, "-o", str(output), "lib.rs"], cwd=tree)
    return output.read_text()


def inspect(run, tree, checked):
    code = compile_mir(run, tree, checked)
    annotated = tree == "body_unwind"
    for prefix in ("", "vf_") if annotated else ("",):
        for method in ("pop", "push_within_capacity"):
            name = prefix + method
            compare(name, extract(code, name), checked, annotated)
    flag = "on" if checked else "off"
    # Concurrent workers must emit complete diagnostic lines.
    sys.stdout.write(f"Checked all inlined blocks in {tree} with overflow checks {flag}\n")


def reject(run, case):
    # Compile changes to both targets or to their shared dependency in
    # fresh production projections. A rustc failure is never a rejection.
    tree = "mir_" + case
    shutil.copytree("original", tree)
    if case == "panic":
        path = Path(tree, "raw_vec/mod.rs")
        head = "    const fn non_null<T>(&self) -> NonNull<T> {\n"
        extra = '        if core::mem::size_of::<T>() == 1 { panic!("cast control"); }\n'
        path.write_text(change(path.read_text(), head, head + extra))
        expected = ("panic_fmt(", "panic_fmt(")
    else:
        path = Path(tree, "vec/mod.rs")
        src = path.read_text()
        if case == "step":
            tests = (("self.len -= 1;", "self.len -= 2;"), ("self.len += 1;", "self.len += 2;"))
            expected = (
                "SubWithOverflow(copy " + LEN + ", const 2_usize)",
                "AddWithOverflow(copy " + LEN + ", const 2_usize)",
            )
        else:
            tests = (
                ("self.len < self.capacity()", "self.len <= self.capacity()"),
                ("self.len == self.buf.capacity()", "self.len != self.buf.capacity()"),
            )
            expected = ("Le(move ", "Ne(move ")
        for fn, (old, new) in zip(("pop", "push_within_capacity"), tests):
            original = section(src, "    pub fn " + fn + "(", "\n    }")
            src = change(src, original, change(original, old, new))
        path.write_text(src)
    code = compile_mir(run, tree, True)
    for name, needle in zip(("pop", "push_within_capacity"), expected):
        blocks = extract(code, name)
        if needle not in blocks:
            raise ValueError("Missing intended change to " + name + " in " + tree)
        if case == "panic":
            if name == "pop" and not re.search(r"panic_fmt\(.*\) -> unwind continue;", blocks):
                raise ValueError("Expected pop unwind")
            if name != "pop" and "drop(_2)" not in blocks:
                raise ValueError("Expected push input cleanup")
        try:
            compare(name, blocks, True, False)
        except ValueError as exc:
            if not str(exc).startswith("Review inlined " + name + "\n"):
                raise
            sys.stdout.write(f"Rejected {case} in compiled {name}\n")
        else:
            raise ValueError("Accepted " + case + " in compiled " + name)
