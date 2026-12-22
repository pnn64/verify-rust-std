"""Audit the worker and lender reborrows in the pinned compiler's NLL MIR."""

from pathlib import Path
import re
import shutil

import check as c
from regions import one, R


def dump(tree, args):
    folder = Path("caller-nll-" + tree).resolve()
    folder.mkdir()
    c.run("Caller NLL " + tree, ["rustc", "+nightly-2026-09-25", *args.split(),
          "-Zdump-mir=round_trip", "-Zidentify-regions", "-Zdump-mir-exclude-pass-number",
          "-Zdump-mir-dir=" + str(folder), "-Zunpretty=mir", "--crate-type=lib", "lib.rs"], cwd=tree)
    return read(folder)


def read(folder):
    def get(fn):
        source = (folder / f"lib.round_trip-{fn}.nll.0.mir").read_text()
        # Adding a marker field shifts local DefIds. Retain all other
        # constraints, regions, source positions and instructions.
        return re.sub(r"DefId\(0:\d+ ~ ", "DefId(0:_ ~ ", source)
    return get("round_trip"), get("keep_prefix")


def locations(text):
    # Keep statement indices within each block. Never infer execution
    # order from the numbers of two different blocks.
    at = {}
    for bb, body in re.findall(r"^    (bb\d+)(?: \(cleanup\))?: \{\n(.*?)^    }", text, re.S | re.M):
        i = 0
        for line in body.splitlines():
            stmt = line.split("//")[0].strip()
            if stmt:
                at[bb, i] = stmt
                i += 1
    return at


def live(text):
    result = {}
    for region, spans in re.findall(r"^\| " + R + r" \| U0 \| \{(.*)\}$", text, re.M):
        points = set()
        for bb, lo, hi in re.findall(r"(bb\d+)\[(\d+)(?:\.\.=(\d+))?\]", spans):
            points.update((bb, i) for i in range(int(lo), int(hi or lo) + 1))
        result[region] = points
    return result


def check(worker, lender):
    values = live(worker)
    at = locations(worker)
    edges = re.findall(r"^\| " + R + ": " + R + r" due to (.*?) at Single\((bb\d+)\[(\d+)\]\)", worker, re.M)
    origins = {r: (bb, int(i)) for bb, i, r in re.findall(r"^\| bw\d+: issued at (bb\d+)\[(\d+)\] in " + R, worker, re.M)}

    def span(origin, label):
        (arg, call, bb, i), = [(a, b, block, pos) for a, b, why, block, pos in edges
                               if why.startswith("CallArgument(") and "::" + label + ")," in why]
        site = (bb, int(i))
        first = origins[origin]
        c.require(any(a == origin and b == arg and (block, int(pos)) == first
                      for a, b, _, block, pos in edges), "Missing reborrow for " + label)
        c.require(site in values[call] and values[call] <= values[arg] <= values[origin],
                  "Invalid call region for " + label)
        return call, site

    parent = one(r"fn round_trip\(_1: &" + R + r" mut Vec<T, A>,", worker)
    result, pushed = one(r"        (_\d+) = Vec::<T, A>::push_within_capacity\(move (_\d+),", worker)
    slot = one(r" +debug slot => (_\d+);", worker)
    ok = one(rf"        {slot} = move \(\({result} as Ok\).0: &" + R + " mut T\\);", worker)
    replaced = one(r"        _\d+ = core::mem::replace::<T>\(move (_\d+),", worker)
    popped = one(r"        _\d+ = Vec::<T, A>::pop\(move (_\d+)\)", worker)

    def origin(place, base):
        return one(f"        {place} = &" + R + rf" mut \(\*{base}\);", worker)

    first, access, last = origin(pushed, "_1"), origin(replaced, slot), origin(popped, "_1")
    push, write, pop = span(first, c.PUSH), span(access, "replace"), span(last, c.POP)
    for (_, site), name, arg in zip((push, write, pop), ("::push_within_capacity", "::replace::<T>", "::pop"),
                                   (pushed, replaced, popped)):
        c.require(name + "(move " + arg in at[site], "Wrong NLL call " + name)
    # Require the return region, Ok projection and slot variable to
    # carry the obligation from the push call through the last access.
    ret = one(rf" +let mut {result}: core::result::Result<&" + R + " mut T, T>;", worker)
    var = one(rf" +let {slot}: &" + R + " mut T;", worker)
    for a, b in ((parent, first), (push[0], ret), (ret, ok), (ok, var), (var, access), (parent, last)):
        c.require(any(x == a and y == b for x, y, *_ in edges) and values[b] <= values[a],
                  "Missing region constraint " + a + " : " + b)
    c.require(origins[access] in values[push[0]] and push[1] not in values[access]
              and values[access] < values[first], "Replacement needs a nested reborrow of the inserted slot")
    c.require(write[1] in values[push[0]] and not values[first].intersection(values[last]),
              "Push must cover replacement and end before the pop reborrow")

    incoming, returned = one(r"fn keep_prefix\(_1: Loan<" + R + r", T, A>, .* -> Returned<Loan<" + R, lender)
    regions = re.findall(r"^\| " + R + ": " + R + " due to BoringNoLocation", lender, re.M)
    (signature,) = {b for a, b in regions if a == incoming and (b, a) in regions}
    c.require((signature, returned) in regions and (returned, signature) in regions
              and f"| {signature} | Local |" in lender, "The original loan must be returned")
    field, child = one(r"        (_\d+) = &" + R + r" mut \(\*\(_1\.0: &", lender)
    steps = locations(lender)
    (call,) = [p for p, line in steps.items() if f" = round_trip::<T, A>(move {field}," in line]
    (move,) = [p for p, line in steps.items() if line.endswith(" = move _1;")]
    c.require(call in live(lender)[child] and move not in live(lender)[child], "The child overlaps the returned loan")


def compare(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    original = dump("source_" + panic, args)
    c.require(original == dump("partition_" + panic, args), "Changed caller NLL " + panic)
    check(*original)
    print("Checked the slot through replacement, disjoint pop and return of the parent", panic)


def overlap(panic, client, *, replacement="core::mem::replace(slot, pending.take().unwrap())"):
    # The unmodified production modules and caller have just compiled.
    # Each control inserts exactly one competing access before replacement.
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    original = f"let original = {replacement};"
    for method, code, message in (
        ("pop", "E0499", "as mutable more than once at a time"),
        ("len", "E0502", "as immutable because it is also borrowed as mutable"),
    ):
        tree = Path(f"overlap_{method}_{panic}")
        shutil.copytree("source_" + panic, tree)
        path = tree / client
        source = path.read_text()
        c.require(source.count(original) == 1, "Review replacement site")
        extra = f"let _overlap = x.{method}();"
        path.write_text(source.replace(original, extra + "\n                " + original))
        log = c.run(f"Overlapping {method} {panic}", [
            "rustc", "+nightly-2026-09-25", *args.split(), "-Zunpretty=mir", "--diagnostic-width=250",
            "--crate-type=lib", "lib.rs",
        ], cwd=tree, negative=True)
        diagnostic = f"error[{code}]: cannot borrow `*x` " + message
        c.require(log.count("error[") == 1 and diagnostic in log and extra in log and
                  "match x.push_within_capacity" in log and original in log, log[-1200:])
        print(f"Rustc rejected overlapping {method} with {code} in {panic}")
