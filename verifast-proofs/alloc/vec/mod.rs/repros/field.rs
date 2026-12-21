// The allocator is a shared reference obtained by lending the original
// allocator field. The pointer fixes T and the allocator type (including
// 'r) during this mutable loan. The wrapper is local to this thread.
use core::marker::PhantomData;
//@ use std::result::Result;

#[repr(transparent)]
struct Field<'s, 'r, T, A: Allocator> {
    ptr: &'s mut Vec<T, &'r A>,
    local: PhantomData<*mut ()>,
}

/*@
pred_ctor field_storage<'r, T, A>(t: thread_id_t, x: *Vec<T, &'r A>)() =
    *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*& lifetime_inclusion('r, id.lft) == true &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + n, cap - n, _);

pred<'s, 'r, T, A> <Field<'s, 'r, T, A>>.own(t, view) =
    full_borrow('s, field_storage::<'r, T, A>(t, view.ptr));

lem Field_own_mono<'s0, 's1, 'r, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*& Field_own::<'s0, 'r, T, A>(?t, ?view) &*&
        lifetime_inclusion('s1, 's0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        Field_own::<'s1, 'r, T, A>(t, Field::<'s1, 'r, T, A> { ptr: view.ptr as *_ });
{
    open Field_own::<'s0, 'r, T, A>(t, view);
    full_borrow_mono('s0, 's1, field_storage::<'r, T, A>(t, view.ptr));
    close Field_own::<'s1, 'r, T, A>(t, Field::<'s1, 'r, T, A> { ptr: view.ptr as *_ });
}

APPEND_SLOT

lem close_same(k: lifetime_t, body: pred())
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, body, ?q) &*& body();
    ens [q]lifetime_token(k);
{
    produce_lem_ptr_chunk restore_full_borrow_(True, body, body)() {
        open True();
    } {
        close True();
        close_full_borrow_strong_();
        leak full_borrow(k, body);
    }
}
@*/

// The caller names 'r explicitly. Its relation to the allocation is
// established by the lender, independent of the lifetime of this call.
fn field_insert<'s, 'r: 's, T, A: Allocator>(view: Field<'s, 'r, T, A>, value: T) -> Result<&'s mut T, T>
// PUSH
/*@
safety_proof {
    let x = view.ptr;
    let t = _t;
    let parent = field_storage::<'r, T, A>(t, x);
    open Field_own::<'s, 'r, T, A>(t, view);
    open_full_borrow_strong_('s, parent);
    open field_storage::<'r, T, A>(t, x)();
    assert Vec(t, ?init, ?aid, ?base, ?capacity, ?len);
    assert array_at_lft(aid.lft, base, len, ?orig);
    assert array_at_lft_(aid.lft, base + len, capacity - len, ?free);
    assert lifetime_inclusion('s, 'r) == true;
    lifetime_inclusion_trans('s, 'r, aid.lft);
    let outcome = call();
    match outcome {
        returning(ret) => {
            match ret {
                Result::Err(item) => {
                    close field_storage::<'r, T, A>(t, x)();
                    close_same('s, parent);
                }
                Result::Ok(ptr) => {
                    assert *x |-> ?inserted;
                    let slot = full_borrow_content_at_lft(aid.lft, t, ptr);
                    close full_borrow_content_at_lft::<T>(aid.lft, t, ptr)();
                    {
                        pred Rest() =
                            *x |-> inserted &*& Vec(t, inserted, aid, base, capacity, len + 1) &*&
                            array_at_lft(aid.lft, base, len, orig) &*& foreach(orig, own(t)) &*&
                            array_at_lft_(aid.lft, base + (len + 1), capacity - (len + 1), tail(free));
                        close Rest();
                        produce_lem_ptr_chunk restore_full_borrow_(Rest, slot, parent)() {
                            open Rest();
                            open full_borrow_content_at_lft::<T>(aid.lft, t, ptr)();
                            assert points_to_at_lft(aid.lft, ptr, ?later);
                            vec::Vec_inv();
                            append_slot(aid.lft, base, len);
                            close own::<T>(t)(later);
                            close foreach::<T>(nil, own(t));
                            close foreach([later], own(t));
                            foreach_append(orig, [later]);
                            close field_storage::<'r, T, A>(t, x)();
                        } {
                            close_full_borrow_strong_();
                        }
                    }
                    full_borrow_at_lft_to_full_borrow('s, aid.lft, t, ptr);
                    close_ref_mut_own::<'s, T>(t, ptr);
                }
            }
            close <std::result::Result<&'s mut T, T>>.own(t, ret);
        }
        unwinding => {
            vec::restore_header(x, 1, init);
            close field_storage::<'r, T, A>(t, x)();
            close_same('s, parent);
        }
    }
}
@*/
{
    unsafe { view.ptr.vf_push_within_capacity(value) }
}
