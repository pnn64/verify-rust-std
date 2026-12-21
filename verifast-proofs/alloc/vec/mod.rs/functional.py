"""Generate an independent method check on the covariant type declarations.

A safe Rust signature triggers a prototype proof in VeriFast. Preserve the API,
then put the very same operations under explicit preconditions in private unsafe
methods. No public method calls the copies. The driver requires identical MIR
within each crate and refinement of both the public and private methods.
"""
from pathlib import Path
import re
import shutil


# These ranges contain only type interpretations and their supporting proofs.
# The explicit Vec, RawVec and RawVecInner resources and invariants remain.
INTERPRETATIONS = {
    "vec/mod.rs": [
        ("pred<T, A> <Vec<T, A>>.own", "@*/"),
    ],
    "raw_vec/mod.rs": [
        ("pred<A> <RawVecInner<A>>.own", "lem_auto RawVecInner_inv<"),
        ("pred<T, A> <RawVec", "lem RawVec_send_<"),
        ("lem RawVec_send<", "lem RawVec_inv<"),
        ("lem init_header_ref<", "@*/"),
    ],
}
VISIBILITY = {"Vec": "pub ", "RawVec": "pub(crate) ", "RawVecInner": ""}
GHOST = re.compile(r"//@[^\n]*|/\*@.*?@\*/", re.S)
SAFETY = re.compile(r"/\*@\s*safety_proof \{.*?@\*/", re.S)
# Only self.as_ptr() is a Vec call. The other as_ptr calls are on NonNull.
ACCESSOR = re.compile(r"\.(ptr|non_null|capacity|len|as_mut_ptr)(?=\(|::)|(?<=self)\.as_ptr(?=\()")


def add_copy(code, ty, name, annotated):
    const = "" if name in ("pop", "push_within_capacity") else "const "
    head = "    " + VISIBILITY[ty] + const + "fn " + name
    start, = (m.start() for m in re.finditer("^" + re.escape(head) + r"\b", code, re.M))
    end = start + re.search(r"^    }$(?!\n    @)", code[start:], re.M).end()
    method = code[start:end]
    public = GHOST.sub("", method)
    private, count = SAFETY.subn("", method)
    if count != int(annotated):
        raise SystemExit(f"Review the safety proof for {ty}::{name}")
    # The independent loan module exercises just these two Vec methods.
    visibility = "pub(crate) " if ty == "RawVec" or name in ("pop", "push_within_capacity") else ""
    private = private.replace(head, "    " + visibility + const + "unsafe fn vf_" + name, 1)
    opening = "\n    {" if annotated else " {"
    signature, body = private.split(opening, 1)
    body = ACCESSOR.sub(lambda m: ".vf_" + m[0][1:], body)
    private = signature + opening + " unsafe {" + body[:-1] + "} }"
    return code[:start] + public + "\n\n" + private + code[end:]


def project(source, tree, selected):
    shutil.copytree(source, tree)
    for module, ranges in INTERPRETATIONS.items():
        path = Path(tree) / module
        code = path.read_text()
        annotated = source == "verified"
        if annotated:
            for first, last in ranges:
                start = code.index(first)
                end = code.index(last, start)
                if "@*/" in code[start:end]:
                    raise SystemExit(f"Unexpected executable code in ghost range at {first}")
                code = code[:start] + code[end:]
        for ty, (_, names) in selected.items():
            if (ty == "Vec") == (module == "vec/mod.rs"):
                for name in names:
                    code = add_copy(code, ty, name, annotated)
        path.write_text(code)


def functional_client(code):
    """Use the same value and loan proof with the two covariant copies."""
    head = "pub(crate) fn round_trip"
    start = code.index(head)
    public = GHOST.sub("", code[start:])
    private, count = SAFETY.subn("", code[start:])
    if count != 1:
        raise SystemExit("Review the round trip safety proof")
    private = private.replace(head, "unsafe fn vf_round_trip", 1)
    for call in ("push_within_capacity(value)", "pop()"):
        if private.count("x." + call) != 1:
            raise SystemExit("Review round trip call " + call)
        private = private.replace("x." + call, "unsafe { x.vf_" + call + " }")
    return code[:start] + public + "\n" + private
