            // Use an intersection with the receiver, independent of
            // the function lifetime used for temporary storage access.
            //@ let local = begin_lifetime();
            //@ let k = lifetime_intersection('a, local);
            //@ close_lifetime_intersection_token(share, 'a, local);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ vec::fund::<T>(id.lft, cap, func_lft, 1/2);
            //@ assert vec::trade::<T>(id.lft, cap, func_lft, 1/2, ?fraction);
            //@ let guard = vec::support::<T>(id.lft, cap, fraction);
            //@ let key = create_ghost_cell(value);
            //@ let frame = saved_vec(t, x, inserted, id, p, cap, n, tail(spare));
            //@ let cell = vec::marked(id.lft, t, slot, key);
            //@ close saved_vec::<T, A>(t, x, inserted, id, p, cap, n, tail(spare))();
            //@ close vec::marked::<T>(id.lft, t, slot, key)();
            //@ close sep(cell, guard)();
            //@ close sep(frame, sep(cell, guard))();
            //@ borrow(k, sep(frame, sep(cell, guard)));
            //@ full_borrow_split(k, frame, sep(cell, guard));
            //@ leak full_borrow(k, frame);

            // Convert without opening k. Only the subsequent replace
            // needs a token for the lifetime of the returned reference.
            //@ vec::activate_slot(k, id.lft, cap, fraction, t, slot, true, key);
            //@ let direct = vec::current(t, slot, key);
            //@ open_full_borrow(share, k, direct);
            //@ open vec::current::<T>(t, slot, key)();
            //@ assert *slot |-> value;
            //@ let next = replacement;
            let original = core::mem::replace(slot, replacement);
            //@ ghost_cell_mutate(key, next);
            //@ close vec::current::<T>(t, slot, key)();
            //@ close_full_borrow(direct);
            //@ leak full_borrow(k, direct);

            // End the loan before reclaiming the slot and the exact
            // fraction. Both lifetime tokens are back before pop.
            //@ open_lifetime_intersection_token(share, 'a, local);
            //@ end_lifetime(local);
            //@ lifetime_intersection_symm('a, local);
            //@ close_lifetime_intersection_dead_token(local, 'a);
            //@ borrow_end(k, sep(frame, sep(cell, guard)));
            //@ open sep(frame, sep(cell, guard))();
            //@ open sep(cell, guard)();
            //@ vec::repay::<T>(id.lft, cap, func_lft, 1/2);
            //@ assert lifetime_token(func_lft);
            //@ assert [share]lifetime_token('a);
            //@ open saved_vec::<T, A>(t, x, inserted, id, p, cap, n, tail(spare))();
            //@ open vec::marked::<T>(id.lft, t, slot, key)();
