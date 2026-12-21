"""Check an additional scoped ownership interpretation on the same Rust body."""
from pathlib import Path
import shutil

from functional import GHOST


# Match the same proof obligations in every projection of lend_slot.
SLOT_CONDITION = "(std::mem::size_of::<T>() == 0 || lifetime_inclusion(k, aid.lft)) == true"


def nonzero_bound(bound):
    return f"""                    if std::mem::size_of::<T>() != 0 {{
                        if lifetime_inclusion('static, aid.lft) {{
                            static_outlives('a);
                            lifetime_inclusion_trans('a, 'static, aid.lft);
                        }} else {{
                            // Rust implied bound for &'a mut Vec<T, A>, checked by rustc (see README).
                            {bound}
                            lifetime_inclusion_trans('a, lft_of_type::<A>(), aid.lft);
                        }}
                    }}"""


def add_guard(source, destination, bound):
    """Add a temporary lifetime token to ownership, leaving the data model intact."""
    shutil.copytree(source, destination)
    path = Path(destination) / "vec/mod.rs"
    original = path.read_text()
    code = original

    def change(old, new):
        nonlocal code
        if code.count(old) != 1:
            raise SystemExit(f"Review the scoped proof near {old!r}")
        code = code.replace(old, new)

    # The fraction stays with the receiver in pop, Err and unwinding.
    own = "pred<T, A> <Vec<T, A>>.own(t, v) ="
    change(own, own + "\n    [?guard_fraction]lifetime_token(lft_of_type::<A>()) &*&")

    # On success, the inverse restores the guard along with the updated array.
    change(f"req {SLOT_CONDITION} &*&",
           "req [?qguard]lifetime_token(lft_of_type::<A>()) &*&")
    slot = "full_borrow_content_at_lft(aid.lft, t, slot)"
    change(f"produce_lem_ptr_chunk restore_full_borrow_(Rest, {slot},",
           f"""close lifetime_token_(qguard, lft_of_type::<A>())();
        let token = lifetime_token_(qguard, lft_of_type::<A>());
        close sep({slot}, token)();
        produce_lem_ptr_chunk restore_full_borrow_(Rest, sep({slot}, token),""")
    change("open full_borrow_content_at_lft::<T>(aid.lft, t, slot)();",
           f"""open sep({slot}, token)();
            open lifetime_token_(qguard, lft_of_type::<A>())();
            open full_borrow_content_at_lft::<T>(aid.lft, t, slot)();""")
    step = "if std::mem::size_of::<T>() == 0 {\n        lend_zst(k, aid.lft, t, slot);"
    change(step, f"split_allocator_loan::<A>(k, {slot}, qguard);\n    " + step)
    convert = "full_borrow_at_lft_to_full_borrow(k, aid.lft, t, slot);"
    change(convert, "lifetime_inclusion_trans(k, lft_of_type::<A>(), aid.lft);\n        " + convert)
    change(nonzero_bound(bound) + "\n", "")
    if GHOST.sub("", code) != GHOST.sub("", original):
        raise SystemExit("The scoped proof changed executable code")
    path.write_text(code)

    # Frame the token through the direct client's precondition and unwind
    # postcondition. Its code derives the slot's bound from the call lifetime.
    client = Path(destination) / "reborrow.rs"
    original = client.read_text()
    code = original
    pre = "req thread_token(?t) &*& t == currentThread &*&"
    unwind = "on_unwind_ens thread_token(currentThread) &*&"
    change(pre, pre + "\n    [?initial_guard]lifetime_token(lft_of_type::<A>()) &*&")
    change(unwind, unwind + "\n    [?final_guard]lifetime_token(lft_of_type::<A>()) &*&")
    if GHOST.sub("", code) != GHOST.sub("", original):
        raise SystemExit("The scoped proof changed the client's Rust code")
    client.write_text(code)
