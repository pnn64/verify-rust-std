"""Check which region rustc uses for the allocator witness and the returned slot.

This is evidence for one Rust implied bound. It is not a VeriFast rule.
Every dump is taken before region erasure, from the pinned rustc itself.
"""

from pathlib import Path
import re

PUSH = "push_within_capacity"
R = r"('\?\d+)"
SPAN = r"vec/mod\.rs:\d+:\d+: \d+:\d+"
ITEM = " fn outlives<'k, B: 'k>() {} outlives::<'a, A>;"


def flags(tree, args):
    folder = Path(f"nll-{tree}-{args.split()[-1]}").resolve()
    folder.mkdir()
    return folder, ["-Zdump-mir=" + PUSH, "-Zidentify-regions",
                    "-Zdump-mir-exclude-pass-number", "-Zdump-mir-dir=" + str(folder)]


def read(folder):
    path, = folder.glob("lib.vec-{impl#*}-push_within_capacity.nll.0.mir")
    # Keep every constraint, type argument, local, location inside a
    # basic block and instruction. Source spans and local DefIds shift
    # when adding ghost lines, the helper, clients or the invariant field.
    dump = re.sub(SPAN, "vec/mod.rs", path.read_text())
    return re.sub(r"DefId\(0:\d+ ~ ", "DefId(0:_ ~ ", dump)


def one(pattern, text):
    matches = re.findall("^" + pattern, text, re.M)
    if len(matches) != 1:
        raise ValueError(f"Expected one NLL match for {pattern}, got {matches}")
    return matches[0]


def check(dump, *, witness=False):
    receiver, result = one(r"fn vec::<impl at vec/mod\.rs>::push_within_capacity\(_1: &" + R +
                           r" mut Vec<T, A>, _2: T\) -> Result<&" + R + r" mut T, T> \{$", dump)
    # This method has just one non-static signature lifetime. Require
    # mutual constraints, not just equality of inferred liveness sets.
    edges = re.findall(r"^\| " + R + ": " + R + " due to (.*?) at (?:All|Single)\\(", dump, re.M)

    def paired(x, reason):
        return {y for a, y, why in edges if a == x and why == reason and (y, x, why) in edges}

    region, = paired(receiver, "BoringNoLocation")
    if paired(result, "BoringNoLocation") != {region} or f"| {region} | Local |" not in dump:
        raise ValueError("Receiver and result need the same local signature region")

    values = dict(re.findall(r"^\| " + R + r" \| U0 \| \{(.*)\}$", dump, re.M))

    # From the pointer passed to write, follow the three mutable references
    # to the Ok field. Each origin must cover the whole receiver region.
    end = one(r"        debug end => (_\d+);", dump)
    arg = one(r"        _\d+ = core::ptr::write::<T>\(move (_\d+), move _\d+\) -> ", dump)
    if one(f"        {arg} = copy " + r"(_\d+);", dump) != end:
        raise ValueError("Write uses a different pointer")
    slot = end
    for _ in range(3):
        slot, origin = one(r"        (_\d+) = &" + R + rf" mut \(\*{slot}\);", dump)
        if values[origin] != values[region]:
            raise ValueError("Slot does not span the receiver lifetime")
    ok = one(r"        _0 = Result::<&" + R + rf" mut T, T>::Ok\(move {slot}\);", dump)
    if (ok, result, "Return(Normal)") not in edges or values[ok] != values[region]:
        raise ValueError("Missing return of the slot at the receiver lifetime")

    if witness:
        # Relate the instantiated item to the annotation, then to the
        # universal region. A type-correct '_ can last just one statement.
        use, typ = one(r"        _\d+ = outlives::<" + R + r", (\w+)>;", dump)
        annotation, = paired(use, "TypeAnnotation(GenericArg)")
        if typ != "A":
            raise ValueError("Witness for another type")
        if paired(annotation, "BoringNoLocation") != {region} or values[use] != values[region]:
            raise ValueError("Witness for a shorter region")
        declared = one(r"\| 0: user_ty: Canonical \{ value: TypeOf\(outlives<'a, A>\), "
                       r"max_universe: U0, var_kinds: \[\] \}, span: vec/mod\.rs, inferred_ty: fn\(\) "
                       r"\{vec::Vec::<T, A>::push_within_capacity::outlives::<" + R + r", A>\}$", dump)
        if declared != annotation:
            raise ValueError("Witness region differs from the declared one")
    elif "outlives::" in dump:
        raise ValueError("Unexpected witness in unmodified method")


def reject(dump, reason):
    try:
        check(dump, witness=True)
    except ValueError as exc:
        if str(exc) != reason:
            raise
        print("Rejected", reason.lower(), "despite identical executable MIR")
    else:
        raise ValueError("Accepted " + reason)


def check_trace(tree, log, bound):
    """Match the actual branch executions in the ordinary prototype only."""
    method = "vec::Vec::<T, A>::push_within_capacity"
    check_start = f"Function '{method}': Function prototype implementation check"
    check_end = f"Verifying function '{method}'"
    block, end, _ = log.partition(check_start)[2].partition(check_end)
    if not end:
        raise ValueError("Missing push prototype or body")
    path = Path(tree) / "vec/mod.rs"
    source = path.read_text().splitlines()
    # The static and allocator conversions are distinct even though both
    # paths, along with zero-sized elements, call the same slot lemma.
    events = {
        "static": "static_outlives('a);",
        "bound": bound,
        "type": "lifetime_inclusion_trans('a, lft_of_type::<A>(), aid.lft);",
        "slot": "lend_slot('a, _t, self, aid, base, len);",
        "ref": "close_ref_mut_own::<'a, T>(_t, slot);",
    }
    sites = {}
    for key, statement in events.items():
        line, = [i for i, s in enumerate(source, 1) if s.strip() == statement]
        action = "Executing statement" if key == "bound" else "Verifying call"
        sites[str(line), action] = key
    steps = re.findall(re.escape(str(path)) + r"\((\d+),[\d-]+\): (Executing statement|Verifying call)", block)
    actual = [sites[step] for step in steps if step in sites]
    if actual != "static slot ref bound type slot ref slot ref".split():
        raise ValueError("Review push prototype execution " + repr(actual))
    print("Checked three slot conversions and one allocator premise in", tree)
