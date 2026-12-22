# Vec Phase 1 with VeriFast

This is a partial solution to [Challenge 23](../../../../doc/src/challenges/0023-vec-pt1.md).
VeriFast checks both generic method bodies and all nine accessors with abort
and unwind enabled in separate runs. The abort run also checks seven
[further targets](#further-targets-under-abort). The main suite checks the receiver in four ways.

* On the original covariant declarations, VeriFast checks the functional
  contracts and three safe methods of a [borrowed view](#exclusive-borrow-checks)
  without `-allow_assume`. A [safe client](#reusing-the-borrowed-view) replaces
  an inserted element and reuses the same view to pop it. The outer caller
  proves the storage lifetime condition for its local loan. Another
  [client](loan_clients.rs) takes the allocation lifetime directly.
* On the public methods, a [scoped token](#allocator-lifetime-token) lets
  VeriFast prove the lifetime bound in the push prototype without
  `-allow_assume`. This check requires a fraction of a lifetime token in
  receiver ownership. [Two safe clients](#direct-use-of-the-public-result)
  call that same method from ordinary borrowed storage. They check the
  returned reference and exact values without a witness argument.
* The [indexed proof](#a-named-allocator-lifetime) gives the allocator
  lifetime a name in a temporary Vec declaration. The safe push prototype
  passes without an assumption or an extra token in ownership. A checked
  witness converts ordinary owned resources to this interpretation and back.
  A [separate proof](#indexing-the-value-behind-a-borrow) attaches an
  index to the value behind an existing mutable borrow.
* The public checks with ordinary ownership remain mandatory. Push needs
  Rust's implied allocator bound only for successful nonzero-sized
  insertions without [static backing](#storage-lifetime). The
  [zero-sized case](#zero-sized-slot-loans) uses the receiver lifetime directly. All public target prototype
  checks use a fixed-parameter harness. The overall proof remains
  [partial](#scope-of-the-result).

A [separate check](#scoped-storage-on-an-existing-vector) exercises the
same methods on an existing vector with ordinary storage at the call boundary.
The [deferred proof](#returning-the-protected-slot) checks a safe wrapper
that returns an ordinary `Result<&mut T, T>`. The caller supplies the
lifetime evidence for its own call through a private zero-sized argument.
The lender recovers the vector for `pop`. A second proof tracks both
input values through those same calls.

Two further safe Rust callers exercise both public methods in both panic modes.
[One](#direct-safe-caller) uses the ordinary push prototype's slot conversion
and restores the original borrow after a short reborrow. The caller
proves the child lifetime bound using a temporary loan.
The [other](#exact-values-across-a-slot-loan) also tracks which values come back through the slot loan, what remains in the vector
and which spare slots changed. Both use the methods' functional contracts.

A [separate proof](#tracking-the-inserted-value-through-one-loan)
uses one push contract for the ordinary reference conversion and the
exact value checks. A second caller exchanges the value twice through
the same reference before recovering the vector and popping. A third
caller checks recovery if dropping the first displaced value panics.
A fourth proves the exact result for any number of exchanges through
the reference, including zero.

A [closed borrow check](#calling-with-a-closed-borrow) takes just
`&mut Vec<T, A>` and the two values. Its safe Rust body calls both public
methods without a view, a witness or an input wrapper. The client can
replace the element and pop without inspecting any array or header field.

The [forwarder](#forwarding-the-reference) returns that public reference
across a function boundary under scoped ownership. Its caller lends
and recovers the required token fractions from ordinary storage.
A [single-crate check](#forwarding-in-one-crate) derives the lifetime
needed by the caller locally and checks recovery on both exits.
A [second client](#lending-from-an-ordinary-borrow-twice) lends the
allocator token twice from an ordinary borrow in the same crate.

Run `bash repros/paired_slot.sh` here for the
[nested replacement proof](REPORT.md#reborrowing-the-slot-for-replacement).
The public proof and exact caller use the same reversible conversion
from a slot and a storage token to a mutable loan. The caller supplies
that token only around `mem::replace`. It recovers the token before
closing the push loan. This check avoids inferring a lifetime bound
from a fractional borrow. The public receiver still needs backing
for expiring storage of nonzero-sized elements.

The [one-pass caller](REPORT.md#returning-the-ordinary-loan-in-one-pass)
takes an ordinary borrowed vector through a transparent view. It returns
the same view, the supplied value and `Some(replacement)`. The proof
uses the same slot permission for both the public reference and
the exact replacement. The worker accesses the element using only
the child lifetime token and this permission. It recovers its call
token before pop. The public push prototype still requires conditional
backing for nonzero-sized storage that can expire. Run
`bash repros/scoped_slot.sh` here after setup for both panic modes,
refinement, borrow checking and the negative tests.

The [shared slot contract](REPORT.md#one-slot-contract-for-both-callers)
lets the public prototype and the caller that replaces and pops an
element use the same push proof. It gives push the header and at
most one spare slot. The lender keeps the initialized prefix, the
remaining spare storage and the right to end the loan. The public
proof still needs conditional storage support. After setup run
`bash repros/segment.sh` here for both panic modes, refinement and
the negative tests.

The [direct loan check](REPORT.md#returning-the-loan-from-push)
moves loan creation into the proof of `push_within_capacity`. The
exact caller receives permission to replace the inserted element
through the returned reference. It can recover the header and pop
only after the child loan ends. The public proof still requires
conditional storage support. After setup run `bash repros/handoff.sh`
here to check both panic modes, refinement and the negative tests.

The [external reservation check](REPORT.md#keeping-the-claim-across-both-calls)
starts with an ordinary borrowed vector. A safe caller gets the same
loan and both elements back after push, replacement and pop. Its
[adapter](repros/prepaid.rs) keeps the right to recover the storage
fraction through both calls and both cleanup paths. A full vector
needs no trade. After setup, run `bash repros/prepaid.sh` here.

A [storage check](#conditional-storage-support) narrows the extra
ownership requirement to allocations with bytes and no static guarantee.

A [destructor client](#single-crate-destructor-client) checks restoration
of both the header and the owned prefix before Rust drops the fields.
A [returning caller](#returning-both-values-in-one-crate) drops the
vector and gives both exact values back to the caller, with cleanup
checked on unwind.

See the [run report and implementation log](REPORT.md) for measurements,
review findings and outstanding obligations.

## Reproduce

From the repository root on x86-64 Linux, use Bash, rustup, Python 3, curl, tar and
shasum. The existing setup script installs the pinned tools on first use. To minimize the
Rust download, run `rustup toolchain install nightly-2026-09-25 --profile minimal --no-self-update`
first. Use a clean environment with `VERIFAST_HOME` unset.

```bash
bash verifast-proofs/alloc/vec/mod.rs/verify.sh
```

From PowerShell in this checkout, using the Debian WSL distribution, run

```powershell
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/verify.sh
```

The wrapper uses temporary LF copies of CRLF shell scripts. The
[toolchain setup](toolchain.sh) looks for rustup and its rustc proxy
on `PATH`, then in `$CARGO_HOME/bin` or `$HOME/.cargo/bin`. This also
works for diagnostic scripts in a non-login WSL shell. Rustup must
be installed inside the distribution.

For the whole suite, including LinkedList and RawVec, use a Linux checkout.

```bash
bash verifast-proofs/check-verifast-proofs.sh
```

The Ubuntu 24.04 job in [verifast.yml](../../../../.github/workflows/verifast.yml)
already runs that script. Each required step propagates failure. The [driver](check.py)
uses fresh temporary directories and only the Python standard library.
It runs up to two checks at once by default. Set `VF_VEC_JOBS` to a
positive integer to adjust the maximum number of workers. Each extra
worker may run another compiler or verifier process. The source checkout and toolchain are
read-only inputs. To port this proof after a library update, run `bash update.sh`
here on a clean proof directory. Resolve any three-way merge conflicts, review the
contracts, refresh the snapshots and rerun verification.

## What is checked

1. Byte-compare both [snapshots](original/) with `library/alloc/src`, before any
   line-ending conversion. Stage the distribution's unannotated
   `tests/rust/safe_abstraction/vec/original` as the surrounding alloc crate.
   Register the `lint` tool, synchronize the `allocator_api` stability version
   in `alloc.rs`, `boxed.rs`, `rc.rs` and `sync.rs`, and take `vec/spec_extend_with.rs`
   from this checkout for compilation. Overlay **both complete modules** from this
   repository. No proof of the remaining context is implied.
2. Run VeriFast on the [annotated Vec](verified/vec/mod.rs), [annotated RawVec](verified/raw_vec/mod.rs)
   and [clients](clients.rs) with `panic=abort`. Require body execution, returns
   and prototype implementation checks for both methods and all nine dependencies.
   Check client body execution and reject inconsistency diagnostics. The input
   annotations allow only the specific lifetime assumption below, plus the
   allocator axiom and two panic cuts of the [further targets](#further-targets-under-abort). The driver
   checks its exact position inside the successful nonzero-size branch
   after the separate proof for static storage.
3. Independently check the same functional contracts on the original covariant
   types. Check the safe loan methods and exercise an actual borrow through
   the replacement and recovery steps. Compare printed MIR from rustc for all eleven
   methods, including both copies of each const accessor, and for the
   round trip caller. Check the Rust lifetime
   bound inside the covariant method and compile a [safe client](repros/borrow.rs).
   Require rustc to reject an overlong lifetime and an overlapping mutable borrow.
4. Check the additional scoped public prototypes. The scoped crates
   also check the indexed methods, the ownership witness and the safe
   round trip. Compare the indexed and unindexed method and caller MIR.
   Check the [ordinary view](direct.rs) with both contracts on one public
   push body. Require identical caller MIR and all three unwind cleanup
   drops. Check both caller prototypes, their bodies, the view constructor,
   its Send and lifetime rules, and the loan and recovery lemmas.
   Repeat all three configurations with `panic=unwind` and unwind checking enabled. The only imported local
   contract is the [checked scalar constant](#unwinding). Every configuration
   verifies the body of `Vec::len`. None uses `assume_correct`. Require the
   [direct caller](reborrow.rs), the [exact value test](round_trip.rs), both
   prototypes and the reborrow recovery lemma in all four public method runs.
   In all six runs require the exact value test and the checked lemmas
   `take_prefix`, `retire_last`, `static_outlives`, `move_zst_cell` and `lend_zst`.
5. In each panic mode, require three successful refinements from production to
   annotated code. Use the plain production types, the same invariant marker on
   both sides, and the covariant types with the private copies below. Require
   every relevant function name and inlining of the constant in each log.
6. Reject all nine implementation mutants at the intended proof obligations,
   and the fourteen mutants of the further targets.
   Also reject missing unwind cleanup in both methods, assuming an unchanged slot
   after the loan, and a strict slice length bound. Two additional checks try
   to reclaim the vector while the element loan is open. Reject missing
   allocator lifetime reasoning and a lost token. For the indexed variant,
   reject missing lifetime evidence and the wrong choice of region.
   In the direct caller,
   reject early access to the parent borrow and missing recovery on unwind.
   Check the caller's allocator loan by removing it, extending it to the
   parent, trying to recover it too soon and leaving it outstanding.
   Test the nested loan for premature access, an overlong slot lifetime and
   missing storage evidence. In the exact value test require rejection of
   a stale slot value, early recovery, overlapping access and an incorrect
   pop result. Check the two zero-sized slot lemmas in isolation and reject
   [eight invalid claims](REPORT.md#zero-sized-slot-loans) across the lemmas,
   the public prototype and the borrowed view. [Five more checks](REPORT.md#storage-lifetime)
   test the storage proof, including its inverse. Eight tests cover the
   two lifetimes, receiver split, exclusivity, slot conversion and cleanup
   of the direct reference contract. Require failure of two stronger
   arithmetic claims and [six MIR rejections](REPORT.md#inlined-control-flow)
   across three modified crates. Independently require
   refinement to reject a changed increment on the normal definitions.
   See the [test matrix](REPORT.md#negative-tests).

There is no `with-directives/` stage. No production files or test configurations are
altered. To make room for ghost steps, `pop` names the new length, base, index and
last value. In the main proof `push_within_capacity` names the receiver
and result lifetime. A [supplemental proof](REPORT.md#original-elided-signature)
uses the original signature with the lifetime elided. Run
`VF_VEC_JOBS=8 bash repros/elided.sh` here after setup. It checks both
panic modes using conditional storage support and the same fixed type
parameters as the public proofs.
The accessors bind intermediate results. `RawVecInner::ptr` makes the shared
reborrow explicit through a raw pointer, using the existing RawVec proof pattern.
A private constant function isolates `T::MAX_SLICE_LEN`. The refinement checker
inlines it and checks all these changes.

## Further targets under abort

The abort run of the fixed-parameter proof checks the following targets.
Their proofs are adapted from the release's
[Vec example](https://github.com/verifast/verifast/tree/26.10/tests/rust/safe_abstraction/vec/verified).

| Target | Functions with contracts | Kind |
| --- | --- | --- |
| `from_raw_parts` | `Vec::from_raw_parts`, `Vec::from_raw_parts_in`, `RawVec::from_raw_parts_in`, `RawVecInner::from_raw_parts_in`, `new_cap` | unsafe |
| `from_nonnull` | `Vec::from_parts` | unsafe |
| `from_nonnull_in` | `Vec::from_parts_in`, `RawVec::from_nonnull_in`, `RawVecInner::from_nonnull_in` | unsafe |
| `set_len` | `Vec::set_len` | unsafe |
| `truncate` | `Vec::truncate` | safe |
| `swap_remove` | `Vec::swap_remove` | safe |
| `remove` | `Vec::remove`, `Vec::try_remove` | safe |

The current library names `from_nonnull` and `from_nonnull_in` `from_parts`
and `from_parts_in`. Each unsafe contract states what the caller supplies:
an allocator, an allocation block of the right layout, or `new_len <= capacity`.
Each safe method has a `safety_proof` from `<Vec<T, A>>.own`. `truncate`
drops the removed suffix with `drop_in_place`. `swap_remove` and `try_remove`
copy bytes with `ptr::copy`. `try_remove` shifts the tail down with one
overlapping copy. It then converts the bytes back to the original values
with the pinned `vals__of_u8s_` rules. Removing the last element copies
nothing. For a zero count the pinned overlapping contract describes
`size_of::<T>()` bytes with an empty byte list, so the proof uses the
non-overlapping case there.

The other configurations stage the same sources with these annotations
blanked, so `-skip_specless_fns` skips the methods there. Blanking keeps
every line in place because rustc names impls by their source position.
Unwind checking of these targets is future work.

Two kinds of trusted step appear only here. The driver audits both.

* **Global allocator.** This crate defines its own `Global`.
  `produce_Allocator_Global` restates the pinned std fact for it with an
  `assume(false)` body. Only `from_raw_parts` and `from_parts` call it.
* **Nested panic helpers.** `swap_remove` and `remove` call a nested
  `fn assert_failed(..) -> !`. Under `-skip_specless_fns` VeriFast 26.10 drops
  every function without a contract. It reads an annotation inside a
  function body as a ghost command. The nested helper can therefore be
  neither specified nor called. Each method cuts its out-of-bounds path
  with `assume(false)` right before the call. The helper is safe code that
  returns `!`, and with `panic=abort` its panic cannot come back to the
  caller. `try_remove`, which does the work for `remove`, has no cut.

Fourteen mutants check the new contracts. Further targets meet these blockers.

* `RawVecInner::reserve` calls a nested `do_reserve_and_handle` that returns
  normally, so no sound cut exists. This blocks `append`, `append_elements`,
  `extend_with`, `extend_from_within`, `spec_extend_from_within`,
  `extend_trusted` and `extend_desugared`.
* `push` and `insert` call `push_mut` and `insert_mut`, which return
  `&mut T`. They need the growth path through `grow_one` and the slot
  loan of `push_within_capacity`.
* `into_boxed_slice` needs contracts for `Box`. The release's proof uses
  four `assume(false)` lemmas and an `assume_correct` for them.
* `into_raw_parts_with_alloc`, `deref` and the slice accessors return
  references. Their safety proofs need allocator and element shares
  inside the Vec share predicate.

## Covariant body checks

VeriFast generates a safety obligation whenever it sees a safe method with a
contract. This couples the body to the type-wide ownership rules. To test the
functional proof independently, [functional.py](functional.py) creates a second
pair of temporary crates with the production type declarations. It keeps the
public Rust methods and generates eleven `vf_` copies in the same impls.
The two target copies are crate-private for the loan tests. The generator
also retains the safe `round_trip` caller and gives its functional proof
a private `vf_round_trip` copy that invokes the two target copies.
The copies use `unsafe fn` so their caller obligations are the explicit functional
preconditions. An outer unsafe block permits calls to the other private copies.
These functions have no callers in the public implementations.

The generator retains the functional resources, lemmas, preconditions,
postconditions, unwind clauses and body annotations. It omits the Vec and RawVec
type interpretations and their `safety_proof` blocks in these runs only.
The separate loan type has its own generated obligations.
It marks calls between the copied methods with the same prefix. For each
source and panic mode, rustc must print identical MIR for each public/private
pair after removing only the `vf_` prefixes from the copied names. The refinement checker also
checks all eleven copies against their production counterparts. VeriFast must
execute the copies through return, with no local ghost assumptions enabled.
The separate runs on the public signatures still require the generated
prototype checks. The additional proof below covers the exclusive borrow.
The [by-value variance obligation](#scope-of-the-result) remains open.

## Ownership and the loan

The proof adapts Bart Jacobs' [VeriFast 26.10 Vec proof](https://github.com/verifast/verifast/tree/26.10/tests/rust/safe_abstraction/vec/verified)
and the [repository RawVec proof](../../raw_vec/mod.rs/). See [LICENSE-VeriFast](LICENSE-VeriFast)
for the upstream MIT notice. The standard library source retains its repository terms.

* `RawVecInner` ties the allocator resource and its lifetime to the non-null base,
  alignment, logical capacity and repeated layout. Nonzero byte counts carry an
  allocation block. `RawVec` chooses the layout for `T`. `Vec` adds the length
  bound. `Vec_inv` and `Vec_inv2` derive the slice and byte bounds. The stable
  buffer value, base pointer and allocation resources are carried through the calls.
* `<Vec<T, A>>.own` additionally owns an initialized `array_at_lft` and
  `foreach(xs, own(t))` for the prefix, followed by `array_at_lft_` of optional
  contents for spare storage. Bits left by a move carry no second ownership
  of the removed element. There is no `Copy`, `Drop`, alignment, concrete allocator
  or test-length restriction. If `size_of::<T>() == 0`, capacity is `usize::MAX`,
  offsets use zero bytes and logical indices still count separate element resources.
* The sharing predicate grants fractional read access to the header and the length
  bound. `init_header_ref` and the share conversion lemmas handle these read loans.
  This suffices for the accessors here. Sharing elements or exposing an allocator
  with interior mutability will require extending that interface.
* `pop` splits the last item from the initialized prefix, discharges
  `assert_unchecked`, opens the typed slot for `ptr::read`, returns its `T` ownership,
  and shifts the spare boundary. The empty branch never opens a slot. The safe
  specification repacks the vector and the `Option`.
* On `Err`, push returns the input and preserves every vector resource. On `Ok`,
  `aligned_offset` proves alignment by list induction. A writable spare slot becomes
  a typed slot at `p + n`. The functional postcondition separates that slot and
  its single element ownership from the header, old prefix and remaining spare
  storage. A client must join them before it can reclaim the whole vector.
* The ordinary push `safety_proof` opens the receiver's full borrow. On failure it restores
  the receiver with `finish_receiver`. On success `lend_slot` saves the
  remaining resources in `Rest`. The checked `restore_full_borrow_` continuation
  accepts **any** later slot contents with ownership, appends that singleton and
  restores the complete Vec borrow. Only the slot is converted into the returned
  mutable reference. A nonzero-sized slot needs the storage to outlive the loan.
  A zero-sized slot uses the conversion below.

The [functional harnesses](clients.rs) quantify over generic inputs.
`pop_client` checks the empty and nonempty postconditions. `empty_storage`
constructs the invariant from an aligned empty header, allocator and zero
bytes, including the maximum logical spare capacity of a ZST. It pops the
empty vector, then passes it to `round_trip`. These two permission-based
tests run with abort.

## Storage lifetime

For a slot that occupies bytes, `lend_slot` needs exactly
`lifetime_inclusion(k, aid.lft)` as its lifetime evidence. Here `k` is
the borrow and `aid.lft` protects the allocation. The ordinary push proof
obtains the inclusion in two ways.

* If the allocation covers `'static`, `static_outlives` proves that it
  also covers the receiver lifetime. The lemma borrows a fraction of the
  persistent static token, converts the loan to a fractional borrow and
  derives the inclusion. It gives up the right to recover that fraction.
  This proof uses no token for `A`.
* Otherwise the proof combines Rust's implied `A: 'a` with the allocator
  invariant. The first step remains an [explicit assumption](#scope-of-the-result).

This distinction applies to the actual verified storage fact. The pinned
specification for `Global` does not establish that its storage is static.
[The diagnostic](repros/obligations.sh) checks that boundary independently.

## Tracking the inserted value through one loan

Run `VF_VEC_JOBS=8 bash repros/tracked.sh` here after setup. This separate check
uses the same successful postcondition for the public push prototype
and for safe callers that inspect the result. It checks both panic modes.

The [loan rules](repros/tracked.rs) put the header, old prefix and
remaining spare slots behind a restoration proof **inside push**. The
caller receives the exact address, an exclusive loan of the initialized
slot and half of a record identifying its value. Reopening the slot
requires a live loan. Updating the record requires both halves.
The public prototype converts this same result to `&mut T`. Its inverse
accommodates whatever owned value the caller leaves behind.

The [driver](repros/tracked.py) rechecks [the existing client](round_trip.rs)
and a second client that calls `mem::replace` twice through one reference.
For inputs `a`, `b`, `c` and spare capacity, the first exchange returns
`a`, the second returns `b` and pop returns `Some(c)`. The caller ends
the loan before recovering the vector. At capacity, it returns all
three inputs without any exchange or pop. In either case the original
buffer, length, prefix and element ownership are preserved.

A [third client](repros/slot_drop.rs) calls `mem::drop` on `a` between
the exchanges. If that drop unwinds, the proof recovers the original
prefix followed by `b`, with the remaining spare slots intact. If it
returns, the second exchange and pop proceed through the same reference.
The client gives back `b` and `Some(c)`. The first result field contains
`Some(a)` only on a full vector, when there was no drop.

The [fourth client](repros/slot_many.rs) pushes `a` and uses the returned
`&mut T` to exchange it with `b` repeatedly. The count can be any `usize`.
With room, pop returns `Some(a)` after an even count (including zero)
and `Some(b)` after an odd count. The caller can keep the other value
or drop it before pop. If that drop panics, the vector retains its
final element and the old spare tail. A full vector returns both inputs.
The public caller needs no slot wrapper, adapter or unsafe block.

The public push prototype uses [conditional storage support](#conditional-storage-support).
The same callers also pass with an ordinary `&mut Vec` and a private copy
of push. A third check uses an ordinary borrowed view on the covariant
types. See the [proof boundaries and controls](REPORT.md#tracking-the-inserted-value-through-one-loan).

## Conditional storage support

Run `VF_VEC_JOBS=8 bash repros/backing.sh` here after setup. This
[supplemental proof](repros/backing.py) checks both public prototypes
without `-allow_assume` under a different receiver interpretation.
The [storage predicate](repros/backing.rs) adds no token when capacity
is zero, the element is zero-sized, or the backing is known to be
static. Otherwise the receiver carries a fraction of a lifetime token.
The lender can choose any duration covered by the allocation.

An [ordinary caller](repros/supported.rs) begins with a closed borrow
of the original vector resources. After a successful push it supplies
half of its own call token when necessary, replaces the inserted value
and gets the token back before pop. The same Rust client also has a
separate exact-value proof. Both run with abort and unwind checking
on the fixed-parameter declaration and the original covariant types.

The caller controls the end of the short loan. The [report](REPORT.md#conditional-storage-support)
distinguishes this case from an escaping reference on a pre-existing
borrow. The latter still needs storage evidence in the general case.
The command also checks the order of zero-sized elements with identical
addresses and tests that the proof does not silently exclude zero
capacity or lengths reaching `usize::MAX`.

## Zero-sized slot loans

When `size_of::<T>() == 0`, the newly initialized element occupies no bytes.
It still has a typed value and one ownership permission. Two checked lemmas
in [the Vec proof](verified/vec/mod.rs) use this distinction.

1. `move_zst_cell` takes a typed cell at one storage lifetime. Converting
   it to bytes exposes the alignment, pointer limits and the fact that the
   empty list decodes to this value. The empty byte array at another
   lifetime needs just the same pointer limits. Converting back gives the
   same typed cell there. The proof starts with an initialized value, so
   it makes no claim that every zero-sized type is inhabited.
2. `lend_zst` applies this conversion under the existing exclusive loan.
   The forward direction uses the receiver lifetime for storage. The
   inverse restores the allocation lifetime after any replacement. Both
   directions require the current element's `<T>.own`. The standard borrow
   conversion now uses reflexivity.

The public push prototype and [borrowed view](loans.rs) both return the
ordinary `&mut T` permission for the entire requested lifetime in this case.
The prefix stays with the lender, even when its elements have the same
address as the slot. [Results and controls](REPORT.md#zero-sized-slot-loans) include
the final insertion at the logical capacity limit.

## Exact values across a slot loan

[`round_trip`](round_trip.rs) takes an ordinary `&mut Vec<T, A>`, a value
and a replacement. Its safe prototype opens the receiver's full borrow and
derives the functional precondition. It closes the same borrow on normal
return and both modeled unwind paths. The executable Rust contains no
unsafe block.

* If the vector is full, push returns the input. The caller returns it with
  `Some(replacement)` without popping. The entire vector and spare storage
  are unchanged.
* With spare capacity, push yields the inserted slot. The proof lends the
  header, original prefix, remaining spare storage and slot together for
  a fresh lifetime within the call and the receiver borrow. Splitting the
  loan exposes only the slot. The vector cannot be reclaimed at this point.
* The slot predicate contains a typed storage permission, the current
  element ownership and half a ghost cell. The lender holds the other
  half. Agreement proves the initial slot contains the input. After
  `mem::replace` the caller must use both halves to record the replacement.
  Closing the slot requires its actual new contents to match this record.
  Neither half confers any ownership of `T`.
* After ending the loan the caller recovers the header, prefix, slot and
  remaining spare storage. The halves identify the later value exactly.
  The caller joins the singleton onto the prefix and calls `pop`. The
  displaced input and `Some(replacement)` come back with their ownership.
  Both header fields, the allocation, capacity and original owned prefix
  are preserved. The first spare slot still records the replacement bits
  in this implementation. It carries no second element ownership. The rest
  of the spare storage is unchanged.

This is a local slot predicate with extra information about the contents.
The public push prototype separately checks conversion to a general
`&mut T` and recovery for arbitrary later contents. The local proof can
use the call lifetime to reach the allocator lifetime. That argument
does not extend to an arbitrary escaping reference.

## Direct safe caller

[`safe_reborrow`](reborrow.rs) takes `x: &'a mut Vec<T, A>` and two owned
values. The Rust code has no unsafe block, extra bound on `T` or explicit
`A: 'a`. It calls the public methods using their functional contracts. Its
own `safety_proof` establishes the required permissions from the generated
prototype, including an arbitrary positive fraction of the parent lifetime
token. The proof follows the [pinned reborrow example](https://github.com/verifast/verifast/blob/26.10/tests/rust/safe_abstraction/tree.rs#L238-L254).

1. Reborrow the receiver at `k`, the intersection of `'a` and a fresh local
   lifetime. Open this child borrow for `push_within_capacity`. If the vector
   is full, `finish_receiver` closes it. End the child and return both inputs
   without calling pop.
2. On success, `lend_allocator` trades half of the current function's token
   for a fraction of the token for `A`. Lend that fraction for `k`. The
   fractional borrow proves that `A` outlives `k`. The caller retains the
   end token for the exact fraction it must return. `Vec_inv` then gives
   the relation from the allocator type to the allocation lifetime.
3. Call [`lend_slot`](verified/vec/mod.rs), the same lemma used by the
   ordinary public push prototype. It closes the receiver borrow with a continuation
   that accepts any later owned value. This gives the caller exclusive
   access to the slot for the entire child lifetime. The header, old
   prefix and remaining spare storage stay inaccessible. Use `mem::replace`
   through the slot and close its borrow.
4. `end_child` ends the local lifetime and recovers the parent borrow and
   its original token fraction. The same proof that `k` is dead lets
   `recover_allocator` reclaim and trade back the allocator token. Only
   then use the parent to call `pop`.
5. On a modeled push unwind, restore the header and finish the receiver
   before ending the child. No allocator token has been borrowed yet.
   On pop unwind the token has already been returned. Restore the shortened
   vector under the parent borrow. Rust cleans up the remaining input in
   each case.

The ordinary check stores no extra token in `Vec.own`. The caller can
supply this proof because it controls when the child ends. Lending the
token for the parent instead leaves the caller unable to retrieve it.
[The small diagnostic](repros/scoped.rs) isolates this distinction. From
the proof directory run `bash repros/obligations.sh --small` after setup.

This proves safe reuse of the receiver. Reopening its abstract full borrow
hides the element identities. [`round_trip`](round_trip.rs) keeps the
exact values available by opening the receiver once around the whole body.

## Exclusive borrow checks

[Loan](loans.rs) is a transparent test type containing a real
`&'a mut Vec<T, A>` and two zero-sized markers. The reference keeps `T` and
`A` fixed during exclusive access. The markers make both parameters visible
to VeriFast's automatic `Send` analysis. The methods have no `Send` bound.
The proof of `Loan_send` transports allocator and element ownership in both
directions when the parameters are `Send`. The proof of `Loan_own_mono` uses
`full_borrow_mono` to shorten the lifetime while leaving the storage type intact.

Loan ownership contains a full borrow of the header, buffer and all elements.
The lender chooses a ghost lifetime `r`. For nonzero-sized elements the
loan must fit in `r`, and the borrowed contents must establish that `r`
fits in the allocation lifetime. The checked inverse must restore the
same `r`. Both inclusions are unnecessary for zero-sized elements.

* `allocator_contents` proves that ordinary vector resources suffice
  when the lender chooses `lft_of_type::<A>()`.
* [`storage_loan`](loan_clients.rs) chooses `id.lft` itself. Its unsafe
  interface requires the storage to cover the receiver borrow when the
  element occupies bytes. It returns an ordinary element loan on `Ok` and
  the owned input on `Err`. In both cases the lender retains the right to
  recover the vector when the loan ends. The precondition has no type
  lifetime bound on `A`.

The safe `Loan::pop` and `Loan::push`
methods consume that loan and forward directly to the checked method copies.
Their prototype proofs must provide the functional preconditions from loan
ownership and restore the receiver on unwind. Successful push returns just the
new slot's full borrow. Its inverse accepts any owned replacement. Failure
returns the input and closes the original loan.

[The loan client](loan_clients.rs) shows how the preconditions can be met.

1. `replace_then_pop` starts with generic vector resources, the input, a
   replacement and the thread token. It creates a fresh lifetime and intersects
   it with the function lifetime. VeriFast proves this intersection lies within
   the allocator lifetime. There is no outlives premise on this client.
2. The client lends the whole vector at the intersection. `from_borrow` builds
   the typed view. `use_loan` obtains the success or failure resources from push.
3. On success, the client opens the returned element borrow with its lifetime
   token, calls `mem::replace`, and closes the borrow. It has no header
   permission here. Both attempts to [recover early](REPORT.md#negative-tests)
   must fail in VeriFast.
4. The client ends the fresh lifetime, proves the intersection dead and uses
   the original end token to recover all vector resources. Only then can it
   call pop. The full-borrow interface hides the values. The separate
   `round_trip` proof checks exact values and preservation of the old prefix.

The scoped client proves an actual call whose reference stays within the
client. It cannot supply an arbitrary externally chosen lifetime to the
public method. The proof of lifetime shortening for a reference also leaves
coercion of an owned Vec between different element types open.

## Reusing the borrowed view

The [`push_borrowed` method](loans.rs) takes `&'a mut Loan<'b, T, A>` and
returns `Result<&'a mut T, T>`. This lets the caller keep the original view
and use it again after the slot borrow ends. There are two lifetime facts
in the proof.

* VeriFast derives `'b: 'a` from the nested receiver type. The declaration
  contains no explicit outlives clause.
* For nonzero-sized elements, `Loan<'b, T, A>` ownership gives
  inclusion of `'b` in the lender's `r`. The checked `open_view` lemma
  derives inclusion of `'a` in `r`. Opening the contents then supplies
  the relation to the allocation lifetime. For zero-sized elements,
  `lend_zst` works without this evidence. The view and the vector
  store no lifetime token for `A`.

The outer borrow protects a pointer field and a second borrow of the vector.
`open_view` splits these resources, saves the inverse that reconstructs
the original view, then applies `full_borrow_unnest` to obtain the vector
at the intersection of the lifetimes. Since `'a` lies inside both, the proof
can shorten that borrow to `'a`. Half the available token lets the function
read the pointer. The other half opens the vector for the existing checked
`Loan::push`. The prototype closes the pointer on success, failure and unwind.
Only the slot borrow escapes on success.

The [normal-return tests](loan_clients.rs) start with the same ordinary
vector contents and two input values as `replace_then_pop`. The outer test
`reuse` chooses the type lifetime of `A` and fits the outer borrow inside
it by intersecting the call with a new lifetime.
`lend_and_reuse` constructs the typed view. The safe function `reuse_view`
borrows that view for a shorter interval. On success it uses `mem::replace`,
ends the inner borrow, recovers the view and consumes it in `Loan::pop`.
On failure it recovers the view and returns both inputs. In either case
`reuse` ends the outer loan and recovers all vector resources.

Both panic modes check `push_borrowed`. The composed client runs in abort
mode. The [region probe](repros/regions.rs) isolates why this proof works
for a view with a named outer lifetime. An ordinary `&'a mut Vec<T, A>` has
no such outer lifetime parameter for the translator to use.

## Allocator lifetime token

The [additional check](guarded.py) changes only ghost code on the same
fixed-parameter definitions. The driver compares the Rust text after stripping
annotations. This check adds `[?q]lifetime_token(lft_of_type::<A>())` to
`Vec.own`. The original push contract is retained as the `values` case.
The [second case](#direct-use-of-the-public-result) gives clients the
ordinary reference directly. Pop keeps its original contract. The
`safe_reborrow` caller's functional precondition and unwind postcondition carry the
token from the opened receiver so that the prototype can close it again.
The driver also checks that this caller's Rust code is unchanged.
In `round_trip` the prototype retains the token across the call without
passing it to the body, so the same proof works in both configurations.

For `safe_reborrow` in this configuration, `lend_slot` takes the receiver's allocator token
fraction in place of its ordinary lifetime premise. It converts the full
receiver borrow to a loan of the new slot paired with that exact fraction. The inverse takes both
back and accepts any owned replacement. The checked `split_allocator_loan`
lemma separates the two borrows, converts the token borrow to a fractional
borrow and applies `frac_borrow_lft_incl`. This derives the allocator
lifetime bound for the returned reference. The other exits restore the
receiver with its token. Both panic modes check this proof without
`-allow_assume`. The separate temporary loan in `safe_reborrow` still
has to be repaid. It is independent of the receiver's token.

A second [generic client](loan_clients.rs), `token_then_pop`, starts with
ordinary vector resources, two values and the thread token. It trades half
of its call token for a fraction of the allocator lifetime token, then lends
that fraction and the whole vector at a fresh lifetime. The same lemma
establishes the bound. On success the client replaces the element through
the loan. Both exits end the lifetime, recover the original fraction through
the borrow end token and trade it back. The success branch then calls pop.

The client uses the covariant borrowed view. Its lender tracks the exact
fraction while the public prototype abstracts over it. There is no general
conversion here from an arbitrary existing `&mut Vec` to the stronger
ownership interpretation. The standard allocator predicate supplies an
inclusion, with no freely disposable token. The check with ordinary
ownership preserves that distinction.

## Direct use of the public result

The [driver](direct.py) adds two cases to the functional contract of
the **same public push body** in both scoped runs. A ghost choice selects
one case at a time. Erasing the annotations leaves the Rust method intact.

* `values` preserves the result, element ownership, header and storage
  permissions in the original specification. The caller arranges the loan.
* `reference(loan, access, frac)` takes the closing permission for an
  ordinary vector borrow. The access lifetime must fit in the loan. It
  also needs to fit in the allocation if the vector has space and the
  new element occupies bytes. On success the method gives the caller
  an exclusive borrow at the exact address `p + n`. The rest of the
  vector stays hidden. On failure it closes the unchanged vector and
  returns the input. On unwind the caller gets the closing permission
  and the resources needed to restore the header.

For the public prototype, [`split_receiver`](split.rs) separates the
token in the scoped ownership predicate from the ordinary vector. Its
inverse accepts any vector satisfying the ordinary predicate together
with the same token fraction. A fractional borrow of the token proves
the allocator lifetime inclusion. This lets the prototype choose the
whole receiver lifetime for both `loan` and `access`.

The [safe caller](direct.rs) starts with a transparent view containing
one mutable reference and two phantom markers. Its ownership is just a
full borrow of the ordinary contents. The checked `from_borrow` constructor
requires that borrow. The caller needs no allocator token, stored lifetime
bound or `Permit` argument.

1. Reborrow at `k`, the intersection of the parent and a fresh lifetime.
   Choose `access` as the intersection of `k` and the current call.
   The call fits in the allocator type lifetime. `Vec_inv` relates
   that lifetime to the allocation.
2. Call `x.push_within_capacity(input.take().unwrap())` directly. The
   input starts as `Some(value)` and `take` leaves `None` for cleanup.
   An `Err` ends the child loan and returns both original inputs.
3. On `Ok(slot)`, use the reference with `mem::replace`. Close the
   element borrow, recover the token for `k`, end the child and reopen
   the parent to call `x.pop()`.

The checked constructor has an explicit unsafe interface for the ordinary
borrow. Neither safe client calls it internally. Both take the view as
input and use the public methods on its reference.

`use_reference` checks these permissions. `use_values` checks the same
Rust operations with the [exact value proof](#exact-values-across-a-slot-loan).
The driver compares both MIR bodies after renaming just the function.
The two proofs establish complementary properties. A caller never gets
both the open vector and an exclusive reference to its last element.

This establishes access during the caller's own reborrow. The ordinary
public prototype still needs a proof for an arbitrary receiver lifetime
that may extend beyond the call.

## Calling with a closed borrow

After the main setup, run the supplemental proof from this directory.

```bash
VF_VEC_JOBS=8 bash repros/closed.sh
```

The worker count is optional and defaults to two. The [driver](repros/closed.py)
checks another contract on each method in temporary copies. All six main
proofs and the stronger exact-value specifications stay in the main runner.

The [plain client](repros/closed_client.rs) starts with `x: &'a mut Vec<T, A>`,
`value: T` and `replacement: T`. Its first operation is
`x.push_within_capacity(value)`. The caller passes a closed child borrow.
Only the method opens the vector header and storage. The full branch
returns the input with its ownership and restores the borrow. On success
the client gets the normal Rust reference with a [protected loan](repros/closed_lemmas.rs).
The loan hides the allocation lifetime. The client gets no direct access
to the vector while it uses the slot.

The checked `grant` lemma converts this loan into the ordinary exclusive
permission at the intersection of the child and the current call. The
client uses `mem::replace`, closes the slot and ends the child. It opens
the recovered parent just far enough to pass the packed `contents`
predicate to `x.pop()`. Pop returns the same kind of predicate and an
owned `Option<T>`. The same two recovery lemmas serve the public prototypes
and the client on modeled unwinds.

The ordinary public check uses the one conditional Rust lifetime premise
in the push prototype. A second check keeps the ordinary receiver and
uses a private copy of push to check the client independently of that
premise. The scoped public check derives the lifetime fact from its
stronger receiver. The covariant check uses the view with the original
declarations. The [results](REPORT.md#calling-with-a-closed-borrow) give
the exact division of obligations and the controls for all four checks.

## Forwarding the reference

Run `VF_VEC_JOBS=8 bash repros/forward.sh` after setup. The worker count
is optional and defaults to two. This [supplemental check](repros/forward.py)
uses the scoped public methods and a [safe forwarder](repros/forward.rs)
whose entire Rust body is `x.push_within_capacity(value)`. The caller
receives `Result<&'a mut T, T>` for the same lifetime as the input borrow.

The proof tracks the exact allocator token fraction in a closed borrow
of the vector and the token together. Push separates the two and derives
the lifetime inclusion before giving the caller a normal exclusive
reference. On success the client uses that reference after the forwarder
has returned, replaces the element, ends the child loan and pops. On
failure it keeps both input values. Ending the loan recovers both the
vector and the original token fraction.

A second crate checks a caller starting with ordinary storage. Its call
token funds the two fractions for the receiver and the allocator. The
caller recovers both on return and unwind. This works for a child whose
end the caller controls. The [report](REPORT.md#forwarding-the-reference)
details the interface check and the remaining gap for an arbitrary
incoming borrow.

## Forwarding in one crate

After setup, run `VF_VEC_JOBS=8 bash repros/local.sh` from this directory.
The [driver](repros/local.py) checks the public call, forwarder, replacement
and recovery together. The [caller](repros/local.rs) needs an ordinary
borrow of the vector and two owned elements. It supplies no lifetime
witness or allocator token.

The vector can stay borrowed longer than the caller needs the inserted
element. The functional contract names these lifetimes separately.
The forwarder returns the actual `Result<&'a mut T, T>`. The caller
chooses its own call lifetime for `'a`, replaces the element on success
and closes the slot before returning. The lender ends the longer child
borrow before calling pop. The unwind proof also recovers the parent.

The [three checks](REPORT.md#forwarding-in-one-crate) distinguish the
scoped public prototype, the ordinary caller using the checked push copy
and the borrowed view on the original covariant declarations. They all
run in both panic modes. Extending the inserted reference to an arbitrary
incoming borrow still requires an additional argument in the ordinary
public proof.

## Lending from an ordinary borrow twice

After setup, run `bash repros/lend.sh` here. The [safe client](repros/lend.rs)
starts with an ordinary closed borrow in a view and calls the same
`&mut Vec<T, A>` helper twice. Each call lends part of its own call token
to fund the public push loan. After replacement and pop, or rejection,
it calls `mem::drop` on the answer. Both exits restore vector permissions and
the entire call token.

Two passes check the same Rust crate. The first proves the
[private adapter contract](repros/lend.rsspec) used by the second.
The public prototypes use scoped ownership. The helper's functional
contract only needs ordinary ownership. The returned reference stays
inside the call. The [report](REPORT.md#lending-from-an-ordinary-borrow-twice)
compares the allocator lifetime checks at that same site in rustc and
VeriFast.

## A named allocator lifetime

The scoped runs also verify a second declaration in the temporary
`indexed` module. This tests whether naming the lifetime is enough to
prove the safe return without storing a lifetime token in the receiver.

[`indexed.py`](indexed.py) projects the actual header, predicates, six
annotated methods and destructor into [the test module](index.rs). The
header has one extra invariant lifetime parameter `'r` and a zero-sized
`PhantomData<fn(&'r A) -> &'r A>` field. The fixed-parameter RawVec is
shared. A well-formed `Vec<'r, T, A>` requires `A: 'r`. The usual ownership
resources are accompanied by the pure fact
`lifetime_inclusion('r, lft_of_type::<A>())`.

* Opening `&'a mut Vec<'r, T, A>` in the generated push prototype gives
  `'r: 'a` through the pinned front end's region rules. Transitivity now
  proves that `A` outlives the returned slot. The inverse in `lend_slot`
  preserves the pure fact across an arbitrary replacement. Neither this
  prototype nor its receiver needs an allocator token.
* The [ownership witness](index.rs) takes the exact resource formula of the
  ordinary, unindexed Vec by value. The driver checks this formula against
  the original `.own` body. The witness trades half of its function token
  to name `lft_of_type::<A>()` as `'r` in a local proof block. Reflexivity
  supplies the pure fact for that choice. `give_index` and `remove_index`
  transfer the resources in both directions, keeping the same buffer and
  length. The witness returns the token before returning the original
  value. It has an explicit unsafe interface with no lifetime precondition.
* The [safe round trip](round_trip.rs) also runs on the indexed declaration.
  The driver checks that stripping ghost code leaves all six Rust methods
  unchanged. It compares their runtime MIR, four const accessors' CTFE MIR
  and the caller's MIR with their counterparts in the same crate. The
  comparison normalizes only the module, impl location and erased lifetime.
  The sibling module uses the same scalar helper, made crate-visible in
  these runs. The main refinement matrix excludes the indexed projection.
  The [destructor check](#single-crate-destructor-client) separately refines
  all six methods within the indexed declaration.
  Ghost type arguments on calls keep the declaration's lifetime index
  explicit. The functional accessor contracts use header permissions
  independent of their elided borrow lifetime. The extra ghost arguments
  do not represent a runtime extension of that borrow.

The by-value witness and the [borrowed conversion](#indexing-the-value-behind-a-borrow)
preserve the ordinary resources. Neither establishes that the index
covers the entire incoming lifetime. The ordinary public prototype still
uses its [explicit lifetime assumption](#scope-of-the-result).

After setup, `bash repros/construct.sh` checks two ways to construct and
drop an indexed vector. In the [direct caller](repros/construct.rs),
the full proof passes with abort. On unwind, implicit drop needs the
header before the caller can apply the [recovery lemma](repros/cleanup.rs).

The [two-crate caller](repros/consumer.rs) passes with unwind enabled.
A [wrapper](repros/through.rs) uses the recovery lemma to supply full
ownership at the call boundary. The [driver](repros/modular.py) checks
the provider before deriving the external contract. It requires cleanup
drops of both the vector and pending answer in rustc MIR and checks
that removing either ownership guarantee breaks verification. The
[report](REPORT.md#construction-with-a-named-lifetime) describes the
cross-crate correspondence and the extra storage used by the entry point
without a named lifetime. For the generic 30-line diagnostic alone, run
`bash repros/construct.sh --small`.

## Indexing the value behind a borrow

After setup, run `bash repros/receiver.sh` here. The
[receiver proof](repros/receiver.rs) keeps the pointer to the ordinary
Vec and gives a name to the allocator lifetime in the *protected
value*. It never casts the pointer to the indexed declaration.

* The safe function `existing` accepts `&'a mut Vec<T, A>` and returns
  the same reference. The proof attaches and removes the index using
  the same closed borrow. It needs no allocator token from the caller.
* `deliver` reads the index under the loan, uses the checked private push
  body and returns `Result<&'r mut T, T>`. The caller must choose an
  index `'r` covered by the receiver and the allocator. The `exchange`
  client uses its own call lifetime and writes through the returned
  reference. Its lender ends the child loan before calling public pop.

Attaching an index alone does not establish that it covers the incoming
lifetime. Trying to grant access for that entire lifetime still fails.
The [report](REPORT.md#indexing-the-value-behind-a-borrow) records the
refinements, compiler checks and negative tests.

## Shortening both lifetimes on the covariant declarations

Run `VF_VEC_JOBS=8 bash repros/covary.sh` after setup. This variation
keeps both production type declarations. The [view](repros/covary.rs)
holds a real `&'a mut Vec<T, A>` and names a second lifetime `'r` for
access to the slot. The proof can shorten either independently. A slot
can escape for any lifetime covered by both. The view can also move
between threads when both `T` and `A` are `Send`.

The caller supplies an ordinary closed loan, chooses a local interval
for access, replaces the inserted value and ends the child loan before
pop. The [report](REPORT.md#shortening-both-lifetimes-on-the-covariant-declarations)
records the comparison with safe public Rust calls. The proof uses
checked private method copies. It still needs evidence that the allocator
covers the requested interval.

## Repeated replacement through one slot

The same `VF_VEC_JOBS=8 bash repros/covary.sh` command also checks
[repeated replacements](repros/repeat.rs). The handle stores the actual
reference returned by push. Each exchange uses the allocation only for
its call and repays that lifetime token. A second proof tracks both
values, ends the loan and restores the whole vector before pop.

For a successful insertion of `x` and a replacement `y`, an even count
(including zero) leaves `x` for pop and returns `y` from the loop. An odd
count leaves `y` for pop and returns `x`. The proof covers every `usize`
count without unrolling. A full vector returns both inputs immediately.
The [report](REPORT.md#repeated-replacement-through-one-slot) explains
the separate drop and unwind tests and the remaining lifetime limitation.

## Direct calls with cleanup

After setup, run `VF_VEC_JOBS=8 bash repros/direct_drop.sh` in this directory.
The [caller](repros/direct_drop.rs) keeps the executable statements of
`construct`. It builds a vector from initialized parts, calls `round_trip`
directly and passes the vector and answer to `finish`. Rust can drop the
local vector immediately if the call unwinds. The [driver](repros/direct_drop.py)
exports a contract derived from checked provider lemmas that restore
ownership on both exits. The outer caller takes its inputs by value and
uses its own call lifetime.

Two safe clients each run `round_trip` twice, returning the vector and
both answers. They prove buffer and length preservation and can recover
the four separately owned input values. One uses the indexed declaration.
The other uses `Vec<T, A>` with [conditional storage support](#conditional-storage-support).

This is a two-crate test. The answer has one transparent field around the
original pair. Both target implementations stay unchanged. The
[report](REPORT.md#direct-calls-with-cleanup) explains the imported
contract, the 19 negative checks and the remaining single-crate failure.

## Single-crate destructor client

After setup, run `bash repros/pending.sh` here. The [client](repros/pending.rs)
owns the vector and two input values. The `drop_job` helper calls
`mem::drop` on this owner. Its safe `Drop` method takes the inputs, calls the existing
push, replace and pop client, and drops the returned pair. On a full vector
the client gets its input back and leaves the spare storage unchanged.

VeriFast checks the destructor body and its generated prototype separately.
The prototype's `safety_proof` runs the [recovery lemma](repros/cleanup.rs)
when push or pop unwinds. If dropping the answer panics instead, the vector
is already whole. In all cases Rust gets ownership of the fields back for
destruction. A Boolean ghost cell distinguishes the two stages.

The [driver](repros/pending.py) checks this pattern both with
[conditional storage support](#conditional-storage-support) and with
[a named allocator lifetime](#a-named-allocator-lifetime). The second
version also constructs the vector from an owned RawVec, the initialized
prefix, spare storage and two owned inputs. The caller supplies no
lifetime token. See the [report](REPORT.md#single-crate-destructor-client)
for the exact checks and restrictions. This caller consumes the answer.
The [original caller](repros/construct.rs) returns the answer on success.
Its unwind proof still fails at implicit cleanup of the local vector.

## Returning both values in one crate

After setup, run `bash repros/returning.sh` here. The [safe `owned`
caller](repros/returning.rs) returns the original input and `Some` of the
replacement after dropping the vector. The `scoped_use` entry point can
start from owned parts without a lifetime token. It takes its input from
a mutable option, which is empty on return and on unwind.

The [driver](repros/returning.py) makes two passes over the same Rust crate.
The first checks `route` against a [prototype](repros/route.rsspec) that
restores the complete vector on both exits. The second uses that prototype
at the call where Rust can immediately drop the local vector. The driver
requires identical executable Rust and identical printed MIR. Both passes
check both targets and the exact push, replace and pop client.

This test uses the [named allocator lifetime](#a-named-allocator-lifetime)
and a private unsafe adapter. The Rust call site fixes the adapter's generic
parameter to exactly that Vec type. The original direct caller still has
split permissions on unwind. The [report](REPORT.md#returning-both-values-in-one-crate)
describes the checks and the remaining trust in the driver.

## Scoped storage on an existing vector

After setup, run `bash repros/storage.sh` here. This separate check starts
with `&mut Vec<T, A>` and the ordinary header and buffer permissions. There
is no index on Vec and no allocator lifetime fact or token in the caller's
input. The client calls the round trip twice on the same vector.

The [storage proof](repros/storage.rs) opens the entire allocation for a
call. Within that scope the public methods use `array` and `array_`. An
initialized element has a typed points-to permission and ownership. Spare
slots have only optional values. This lets `lend_slot` close the element's
full borrow directly. Its inverse accepts any replacement. The allocation
identity and base pointer stay fixed, so the caller can close the same
allocation even if the initialized range changed.

The [driver](repros/storage.py) checks both public prototypes and bodies in
both panic modes without `-allow_assume`. It compares the selected MIR with
the fixed-parameter proof. The [adapter](repros/storage_adapter.rs) checks
entry, return and both unwind paths for an ordinary caller. A separate
[client crate](repros/storage_client.rs) checks a safe function on a local
view and two callers with explicit resource contracts. The driver and
rustc connect the two crates as described in the
[report](REPORT.md#scoped-storage-on-an-existing-vector).

The caller's function lifetime covers the complete round trip. Returning
the inserted reference beyond that scope would leave the allocation open
when the caller must return its lifetime token. The ordinary public push
obligation for an escaping reference remains open.

## Returning the protected slot

The [deferred proof](repros/deferred.rs) keeps the allocation lifetime on
the slot while it crosses a function boundary. The receiver starts with
ordinary storage. The outer caller needs no extra allocator token or
outlives premise. After setup run both checks here.

```bash
bash repros/deferred.sh
bash repros/deferred_refine.sh
```

The [driver](repros/deferred.py) checks the generic push body twice, once
with its original value contract and once with a contract that returns
the loan. Both use private copies with explicit preconditions. On success
the second proof puts the header, prefix and tail into the same restoration
proof as `lend_slot`. The caller gets the bare `Ok(&mut T)` address and a
full borrow whose contents are protected by the allocation lifetime.

* `reuse` calls the second copy directly. It narrows access to the
  intersection of the child borrow and its own function lifetime. There
  it obtains the ordinary exclusive slot permission, replaces the element,
  ends the child, recovers the parent and calls pop.
* `acquire` returns a private `Slot<'a, T, A>` for the entire named lifetime.
  The only data field is the returned `&'a mut T`. Lifetime shortening and
  `Send` are checked for the handle.
* `issue` calls `acquire` and returns `Result<&'k mut T, T>`. Its extra
  argument `Permit<'k, A>` proves that `A` outlives `'k`. Rust's `'a: 'k`
  bound allows shortening the loan. The wrapper proves the ordinary
  reference permission for all of `'k` before returning.
* `receive` constructs the witness for its own function lifetime from
  VeriFast's rules for generic functions. It calls `issue` and replaces
  the element through the plain reference. The full branch returns the
  original input and the unused replacement.
* `resume_loan` gives `receive` a short borrow. It ends the borrow on
  both outcomes and calls `pop` only after a successful insertion.
  The prototype checks restoration on unwind at either operation.

Reopening the parent borrow hides the identities of the elements. The
[additional proof](repros/deferred_exact.py) checks the same Rust calls
with the value contracts. It proves that the original input comes back
from replacement and the replacement comes back from `pop`. If the vector
is full, both inputs come back unchanged. The driver compares the compiled
bodies of both versions, including their cleanup blocks.

Both panic modes cover the ordinary fixed-parameter receiver and a borrowed
view on the original covariant declarations. This proves safe use of the
protected slot by these clients. The ordinary public `push_within_capacity`
prototype still needs a proof of the standard `&mut T` permission for the
whole receiver lifetime at return for nonzero-sized elements.
See the [results and negative tests](REPORT.md#returning-the-protected-slot).

## Unwinding

The pinned specification allows `NonNull::cast` to unwind. Even
though the implementation is a transmute, we now follow the possible unwind
edge in the verifier. On this edge the header is split across read-only
references. `restore_header` ends the nested loans in reverse order.

* **Push** unwinds before the write or increment. The compiler-generated cleanup
  drops the input using the prelude's generic drop contract and thread token.
  The original prefix, spare slots, allocator and header are recovered, and
  the receiver's full borrow is restored.
* **Pop** has already decremented its length. The unwind postcondition accounts
  for the old initialized prefix and the shortened header. The safe-caller proof
  restores the shorter vector and its spare capacity. As Rust permits, it
  relinquishes ownership of the last value on this hypothetical path. This
  allows a leak on unwind. Normal return still transfers that value exactly once.
  The shared `retire_last` lemma preserves the precise shortened prefix
  and first spare slot in the method, the borrowed view and both callers.

**Inlined control flow.** The [main check](inlined.py) also compiles
the two original methods and their covariant proof versions with
`panic=unwind` and MIR inlining. It checks every executable basic
block with overflow checks both on and off. In these builds the cast
reduces to a pointer conversion. With overflow checks on, the only
edges that can propagate a panic are the length arithmetic checks.
Both method bodies invoke a [checked lemma](inlined.rs) proving the
arithmetic bounds and the conditions used by rustc's two `assume`
instructions in pop. The [report](REPORT.md#inlined-control-flow)
describes the scope of this compiler check.

Run `bash repros/cast.sh` here after setup to isolate the cast contract,
the translation of its `transmute` expression and the different
`NonNull::new_unchecked` contract. No result from this comparison
is imported into the proofs.

**Implicit destructors.** The pinned translator checks the ownership
required to drop a value but can miss the panic path from a MIR `Drop`
terminator. The main runner checks the generated MIR. Pop and the
accessors have no implicit drops. The only one in push is cleanup of the
pending input, where a second panic terminates execution. The slot,
lending and destructor clients use explicit `mem::drop` calls when testing
a destructor that can unwind to its caller. Run `bash repros/drop_edges.sh`
after setup with Python 3.11 or newer for the [diagnostic and limits](REPORT.md#destructor-unwind-coverage).

With unwind checking enabled, the pinned translator gives `T::MAX_SLICE_LEN`
the type `fn_outcome<usize>` where the comparison needs a scalar. The verified
source puts just this constant in `max_slice_len__VeriFast_wrapper<T>()`.
All three abort runs check the helper against the prelude's slice limit formula.
The [driver](check.py) requires runtime and const-eval MIR in both panic modes
to contain exactly an assignment of that constant and a return. It copies the
checked contract into a temporary `maximum.rsspec`, leaves the helper without
annotations in the three unwind crates and supplies the header via `-extern_spec`.
This step relies on the driver and rustc to rule out any unwind in the helper.
VeriFast verifies `len` itself in every run, including the comparison and the
precondition of `intrinsics::assume`. The harnesses
in [clients.rs](clients.rs) and [loan_clients.rs](loan_clients.rs) run with
abort. Both [`safe_reborrow`](reborrow.rs) and [`round_trip`](round_trip.rs)
also run with unwind. On a push unwind Rust drops the unused replacement.
On a pop unwind it drops the displaced input.

## Scope of the result

**Type variance.** The release cannot discharge the needed ownership transport for
covariant Vec and RawVec with the available lemmas. The proof harness adds
`_fixed: PhantomData<fn(T, A)>` beside the existing marker in RawVec and initializes
it in constructors. The combined occurrences fix both parameters, as required
during an exclusive loan, while keeping them arbitrary. Neither source
snapshot includes this field. The harness changes the type declaration, so the
refinement passes and identical method MIR provide evidence about method bodies
only. They do **not** prove equivalence of the two type interpretations, Rust
layout equivalence, or soundness of covariance for arbitrary Rust clients.
After setup, `bash repros/variance_loans.sh` checks the difference between
by-value and borrowed lifetime coercions on the production definitions.
It compares all four safe callers' complete MIR on the production and
proof types under both panic strategies. The two clients using a local
`Option` have three cleanup drops each. The other two have two each.
Rustc must reject a pop while the returned reference is still in use.
It also type-checks [safe uses of the borrowed view](repros/loan_traits.rs) and
tests the rejection of overlong lifetimes, missing `Send` bounds and overlap,
including a slot that would outlive the borrow of its view.
Run `bash repros/obligations.sh` here to compare the lifetime rules in
isolation and check the caller's temporary loan. VeriFast proves a safe
coercion from `&'b mut T` to `&'a mut T` but cannot derive equal sizes or
alignments for the two reference types in that proof. Given a full
borrow for each reference in an initialized prefix, [`shorten_prefix`](repros/regions.rs)
checks the shorter permissions at every index. Retyping the unchanged
array still needs a byte decoding proof. The full diagnostic also tests element size,
length preservation and the allocator lifetime in the staged modules.

After setup, `VF_VEC_JOBS=8 bash repros/transport.sh` checks the
[conditional ownership proofs](REPORT.md#by-value-covariance) and a
Rust coercion from `Vec<T, &'b A>` to `Vec<T, &'a A>`. The coercion takes
an allocator share at `'b` and a bound `'b: 'a`. The [lender](repros/lend_vec.rs)
derives the share by borrowing the allocator field of an existing
`Vec<T, A>`.

In both panic modes, [`field_insert`](repros/field.rs) returns an ordinary
`&'s mut T` on success for the full lifetime of a mutable borrow of the
**temporary** vector. The lender proves that its allocator reference
fits in the allocation lifetime. An explicit Rust bound relates that
reference to `'s`. The proof uses the covariant declarations, with no
extra allocation token or ghost assumption. The caller replaces the
inserted value, ends the slot loan and pops the replacement. The
[unwind caller](repros/unwind_client.rs) protects the temporary header
before the call and recovers the original buffer on both exits.

The check compares caller MIR with public calls, runs two refinements
and requires 33 VeriFast failures and one rustc rejection. It runs
separately from the main command. The source vector's full incoming
lifetime can exceed the loan made by this lender.

A [zero-sized element check](REPORT.md#zero-sized-prefix-conversion) runs with
`VF_VEC_JOBS=8 bash repros/zero_transport.sh`. It proves that one matching
input suffices to convert an arbitrary nonempty initialized prefix. The
decoder is proved locally. The check transfers ownership of every element
and exercises push, replacement and pop in both panic modes. It requires
element subtyping and equal alignment for nonempty vectors.

The [owned client](repros/zero_move.rs) consumes an ordinary Vec and
writes its new header into uninitialized storage. It carries the same
allocator, pointer, capacity and length through the move. For empty
vectors it also handles unrelated nonzero-sized element types of equal
size and alignment. The separate [fieldwise client](repros/zero_client.rs)
starts with a converted header and can change the allocator type.
The automatic whole-buffer upcast still needs pointer, allocator
and length facts.

For vectors of mutable references, run `VF_VEC_JOBS=8 bash repros/refs.sh`.
The [client](repros/refs_client.rs) takes a `Vec<&'b mut T, A>` and
checks the [size and alignment](repros/refs_layout.rs) of both reference
types. With matching layouts it moves the header into storage for a
`Vec<&'a mut T, A>`. A [linear pass](repros/refs_slots.rs) shortens
each initialized reference and writes it back to the same slot. Push,
replacement and pop then preserve the converted prefix in order. With
different layouts the client returns the original Vec and both inputs.

The caller supplies one full borrow per reference and inclusion of `'a`
in `'b`. VeriFast checks both outcomes without a layout premise.
Independently, optimized rustc MIR selects the matching branch for
generic `T` and `A`. This [additional proof](REPORT.md#shortening-stored-mutable-references)
uses an explicit loop only in the test client. Implicit coercion still
needs a proof that the unchanged bytes decode at the target type.

To check the two methods with access to at most one element, run
`VF_VEC_JOBS=8 bash repros/frame.sh`. This [separate proof](REPORT.md#keeping-the-prefix-with-the-caller)
leaves the initialized prefix with the caller. Push gets the first spare
slot if there is one. Pop gets the last initialized slot if there is one.
The [caller](repros/frame_client.rs) temporarily shortens the reference
lifetime on a scratch header, replaces a pushed reference through the
returned slot and pops the replacement. It recovers its original Vec
without walking or rewriting the prefix. The proof uses the existing
`foreach(xs, own(t))` permissions for the prefix and shows how to
recover the vector on unwind.

The scratch header is raw storage. Only the original header can be
dropped as an owned Vec. This result is specific to calls that leave
the old prefix untouched. Reading an arbitrary element through the
shortened type still needs a representation argument.

To check the same one-slot contracts on the public methods, run
`VF_VEC_JOBS=8 bash repros/partition.sh`. This [supplemental proof](REPORT.md#recovering-the-full-vector-contracts)
checks the full normal and unwind postconditions from `verified/vec/mod.rs`
after restoring the caller's portion of the vector. A [safe client](repros/partition_client.rs)
keeps the initialized prefix and untouched spare tail across an entire push,
replacement and pop. Its view needs ordinary storage only. The public
push prototype still uses [conditional backing](#conditional-storage-support)
for an escaping reference. Both public proofs use the fixed-parameter
harness and run without `-allow_assume`.

To test which storage lifetime a single call needs, run
`VF_VEC_JOBS=8 bash repros/entry.sh`. The [Entry proof](REPORT.md#checking-storage-for-one-operation)
lets the caller use a full vector for the entire borrow even if the
allocation can expire. Pop can make room in that vector. A new push
then needs a fresh check for the new length. The
[temporary view](repros/entry.rs) keeps the record outside ordinary
Vec ownership. A nonzero-sized insertion into spare space still requires
the storage to cover the returned reference.

To start with a closed ordinary loan and get it back with both owned
values, run `VF_VEC_JOBS=8 bash repros/scoped_entry.sh`. The
[safe caller](repros/scoped_entry.rs) uses a child borrow to push,
replace and pop. The [two checks](REPORT.md#returning-the-ordinary-loan-and-both-values)
verify the private adapter and then the caller against the same interface.
The call fits inside the child borrow. The inserted reference stays
inside the call.

To check how a returned slot becomes a mutable reference, run
`VF_VEC_JOBS=8 bash repros/closed_slot.sh`. The [conversion](repros/closed_slot.rs)
works while the loan stays closed. The [client](repros/closed_slot_client.rs)
then opens it, replaces the element and recovers both lifetime tokens
before pop. The [report](REPORT.md#converting-a-closed-slot-loan)
explains when the lender still has to supply a storage token.

To check recovery when the fraction is hidden from the borrower, run
`VF_VEC_JOBS=8 bash repros/deposit.sh`. The [safe client](repros/deposit_client.rs)
keeps the replacement in the vector. The [lender](repros/deposit_return.rs)
recovers the whole ordinary vector and the fraction after the
reference expires. The [report](REPORT.md#recovering-a-hidden-storage-fraction)
explains why this still requires a link between the loan and the lender.

**Lifetime.** Apart from the [further targets](#further-targets-under-abort),
the sole local ghost assumption is
`assume(lifetime_inclusion('a, lft_of_type::<A>()));` on successful push
when `size_of::<T>() != 0` and the allocation does not cover `'static`
in the ordinary fixed-parameter harness. Rust infers `A: 'a` from
`&'a mut Vec<T, A>` under the
[implied bound rules](https://doc.rust-lang.org/reference/trait-bounds.html#implied-bounds).
The compiler checks `implied_bound` in `clients.rs` by passing `A` to a function
requiring that bound. A second compiler check inserts a type-only use of
`outlives::<'a, A>` into a temporary copy of the covariant push method and
requires identical selected MIR. Before either ordinary public proof,
the [region checks](REPORT.md#checking-the-receiver-lifetime) require
rustc to link this witness to the same lifetime as the receiver and
the returned slot. A shorter witness and a witness for `T` must be
rejected even when they compile to the same instructions. Replacing
`'a` with `'static` must fail in rustc.
The main runner also reads rustc's [inferred outlives bounds](REPORT.md#negative-tests)
on a temporary field of exactly this receiver type. Moving `A` outside
the reference removes its inferred bound. Translating the compiler result
into the VeriFast lifetime fact remains external. VeriFast proves the
subsequent inclusion in the allocation lifetime.
No element, address, access right or target postcondition is assumed.

**Zero-sized types.** The existing RawVec proof reports conflicting size
rules for `MaybeUninit<T>` in `into_box`. Neither target uses that
conversion. The [diagnostic and boundary tests](REPORT.md#zero-sized-types-and-the-rawvec-warning)
isolate this warning and test that the Vec proofs cannot exclude empty or
maximum-length ZST cases. Run `bash repros/zst.sh` here after setup.
A separate [struct diagnostic](REPORT.md#positive-size-rule-for-rust-structs)
runs with `bash repros/struct_size.sh`. It reproduces a false positive
on a transparent Rust wrapper even without an inconsistency warning.
The wrapper and the intentionally false claim stay outside the proof crates.

**Paths and aliasing.** The main proofs use `-skip_specless_fns`. Only the abort runs
use `-ignore_unwind_paths`. Overflow and shared-reference checks
remain enabled. VeriFast 26.10 translates mutable reference creation as address
formation. The slot permission, value, alignment, address, lifetime conversion and
restoration proof are essential. The pinned fractional-borrow helper lemmas
for initializing shared references are also flagged upstream for soundness
review. Full Rust retagging and aliasing semantics remain
outside the result. See the [trust inventory](REPORT.md#trusted-dependencies) and
[small probes](REPORT.md#pinned-release-probes).
