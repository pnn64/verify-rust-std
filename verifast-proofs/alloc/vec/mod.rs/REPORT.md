# Phase 1 verification report

The integrated suite ran on 2026-12-20. The Vec suite ran again on
2026-12-21. The [closed borrow](#calling-with-a-closed-borrow),
[forwarding](#forwarding-the-reference), [single-crate forwarding](#forwarding-in-one-crate),
[conditional storage](#conditional-storage-support),
[single-crate destructor](#single-crate-destructor-client),
[returning caller](#returning-both-values-in-one-crate),
[temporary loan](#lending-from-an-ordinary-borrow-twice),
[direct calls](#direct-calls-with-cleanup),
[tracked loan](#tracking-the-inserted-value-through-one-loan),
[borrowed allocator](#returning-a-slot-through-the-borrowed-allocator),
[zero-sized conversion](#zero-sized-prefix-conversion),
[stored mutable references](#shortening-stored-mutable-references),
[shared slot contract](#one-slot-contract-for-both-callers),
[direct slot delivery](#returning-the-loan-from-push),
[external reservation](#keeping-the-claim-across-both-calls),
[repayment](#recovering-a-hidden-storage-fraction),
[closed slot conversion](#converting-a-closed-slot-loan),
[returning the loan and both values](#returning-the-ordinary-loan-and-both-values),
[storage for one operation](#checking-storage-for-one-operation),
[full postconditions](#recovering-the-full-vector-contracts),
[one-slot calls](#keeping-the-prefix-with-the-caller),
[inlined control flow](#inlined-control-flow) and
[receiver lifetime](#checking-the-receiver-lifetime) checks ran on
2026-12-21, local time in Paris.
The [one-pass ordinary caller](#returning-the-ordinary-loan-in-one-pass)
ran on 2026-12-22 in Paris at commit
`e7675c71520ffc8dbdbfb472ff7f9771470126ee`.
The [nested replacement check](#reborrowing-the-slot-for-replacement)
ran on 2026-12-22 in Paris on top of
`9411a76b43386a12a30c86be9f80ef0de893c027`, with the new proof
and shared runner changes in the working tree.
The Linux proof workspace was exported from
`a53917f2dabe292e2c7fa9d23e15ccdc423f163d` with the proof changes below.
The shared checkout advanced to `11e06d763255a22680c944caceb2c2a4a95d9614`.
The [shared slot contract](#one-slot-contract-for-both-callers)
run started on that revision. During its final negative tests the
checkout advanced to `e7675c71520ffc8dbdbfb472ff7f9771470126ee`.
That update changed no files under `library/alloc/` or `verifast-proofs/`.
These first three revisions have identical VeriFast scripts, workflow,
challenge text and production modules used by these checks. The first
Phase 1 commit added the Vec proof and its integration. The comparison
between the two workspaces covered 212 files before that commit and 215
with the nested check. All matched after normalizing line endings. That comparison
covered the Vec and RawVec modules, `vec/spec_extend_with.rs`, the
LinkedList module and the proof trees excluding the guides and this
report. Both snapshot checks also passed on the current checkout
without normalization.

This is method-level feasibility evidence. Both targets are **partially machine-verified**
against the full Challenge 23 goal. The [proof guide](README.md) explains the
predicates, borrower protocol and exact differences between verification inputs.

## Status

| Obligation | Result |
| --- | --- |
| `Vec::pop` body | **Fully machine-checked in the stated model** on normal paths, generic in `T, A`, symbolic length and capacity. Empty preserves the entire state and reads no slot. Nonempty proves the decrement, strict capacity assertion, pointer bounds, alignment, initialized last read, exact `Some`, prefix ownership, spare slot, unchanged buffer and transfer of the removed element. |
| `pop` safe callers | **Partial**. Generated prototype check and explicit `safety_proof` passed. No ghost assumption in this method. Fixed-parameter harness and platform/model qualifications apply. |
| `Vec::push_within_capacity` body | **Fully machine-checked in the stated model** on normal paths. A full vector returns the owned input unchanged, without a write. Otherwise the proof consumes a spare slot, proves a valid aligned write and exact increment, preserves the allocation, allocator, capacity and old prefix, and splits out the new owned value at the exact `Ok` address. |
| `push_within_capacity` safe callers | **Partial**. The ordinary prototype imports one outlives fact only for successful nonzero-sized insertions without static backing. A second prototype check derives that fact from a scoped token in the receiver. The exclusive loan and reconstruction for an arbitrary replacement are checked. Translation of the implied lifetime bound and complete Rust reference semantics remain outside the proof. |
| [Receiver lifetime](#checking-the-receiver-lifetime) | **Passed in both panic modes**. Rustc ties the allocator witness to the full result region. The [elided push signature](#original-elided-signature) passes VeriFast under conditional storage support. The ordinary assumption is unchanged. |
| [Tracking the inserted value](#tracking-the-inserted-value-through-one-loan) | **Passed in both modes under three receiver interpretations**. Push issues one exclusive loan for both the safe reference conversion and exact clients. A safe caller recovers the exact vector after any `usize` number of exchanges, including on unwind from dropping the outside owner. The public push prototype uses conditional storage support. |
| [Conditional storage support](#conditional-storage-support) | **Passed in both modes**. Public prototypes need no extra token for zero capacity, zero-sized elements or known static backing. Expiring storage with bytes still requires a fraction for a lifetime it covers. Ordinary view clients check borrowing and exact values separately. |
| [Storage lifetime](#storage-lifetime) | **Machine-checked in both modes**. Static backing suffices in the ordinary prototype. The covariant loan methods support a lender-selected lifetime, including the allocation lifetime itself. The generic proof does not identify `Global` storage with `'static`. |
| [Zero-sized slot loans](#zero-sized-slot-loans) | **Machine-checked in both modes**. An initialized zero-sized element yields the ordinary `&mut T` permission for the full receiver lifetime without an allocator bound. The original covariant declarations are covered through the borrowed view. |
| [Named allocator lifetime](README.md#a-named-allocator-lifetime) | **Machine-checked in a separate indexed declaration**. The public push and pop copies and the safe round trip pass in both modes. A pure lifetime fact replaces the token in ownership. The by-value witness also supports the borrowed conversion below. |
| [Indexing the value behind a borrow](#indexing-the-value-behind-a-borrow) | **Passed in both modes**. A safe function attaches and removes the index for an existing ordinary receiver. A second client uses a call-local index to receive the slot, replace it and recover the vector for pop. The full incoming lifetime is still out of reach. |
| [Shortening both lifetimes](#shortening-both-lifetimes-on-the-covariant-declarations) | **Passed in both modes**. A transferable view of the original covariant declarations supports independently shorter receiver and access lifetimes. It returns an exclusive slot for a common subregion. The caller recovers the receiver for pop. |
| [Repeated replacement through one slot](#repeated-replacement-through-one-slot) | **Passed in both modes**. A generic loop preserves both owners and proves the exact pair and spare slot for any `usize` exchange count. A second proof uses the handle through a closed borrow. Both helpers restore the element on explicit destructor unwind. |
| [Existing borrowed vector](#scoped-storage-on-an-existing-vector) | **Passed for scoped use**. The public methods pass on direct arrays in both modes. The caller starts and ends with ordinary storage and runs twice with unwind enabled. An escaping nonzero-sized slot is outside this check. |
| [Forwarding the reference](#forwarding-the-reference) | **Passed in both scoped runs**. A safe function returns the public result for its input lifetime. A separate caller starts with ordinary storage and lends two fractions of its call token. Both are recovered on both exits. |
| [Forwarding in one crate](#forwarding-in-one-crate) | **Passed in both modes**. An ordinary caller uses a locally chosen lifetime to receive the forwarded reference, replace the element and recover the vector. The public push prototype uses scoped ownership. Two independent checks use private copies. |
| [Temporary loan](#lending-from-an-ordinary-borrow-twice) | **Passed in both modes**. A safe client starts with an ordinary view and makes two consecutive calls. Each returns ordinary permissions and the call token on both exits. The public push prototype uses scoped ownership. |
| [Closed borrow](#calling-with-a-closed-borrow) | **Passed in both modes**. A safe client passes an ordinary closed borrow to public push and uses the returned reference before public pop. A separate proof checks that client with the copied push body and no allocator assumption. The ordinary public prototype still needs Rust's implied bound. |
| [Direct public result](#direct-use-of-the-public-result) | **Passed in both scoped runs**. Two safe clients use one public push body from a view of ordinary storage. One gets the exclusive reference directly. The other proves exact values through replacement and pop. Neither passes a lifetime witness. The underlying public prototype still uses the scoped token. |
| [Returning the protected slot](#returning-the-protected-slot) | **Passed in both modes**. A wrapper returns `Result<&'k mut T, T>` with a caller-proved lifetime witness. Its caller replaces the element. The lender ends the child loan and pops. An additional proof tracks the two exact values through these same calls. The public prototype still lacks that witness for arbitrary borrows. |
| [Returning both values in one crate](#returning-both-values-in-one-crate) | **Passed in both modes**. A safe caller returns the exact owned pair after dropping the indexed vector. A separate entry point needs no caller-supplied lifetime token. Two passes check the same Rust crate with a private unsafe adapter. |
| [Single-crate destructor client](#single-crate-destructor-client) | **Passed in both modes**. A safe `Drop` implementation consumes the result and restores the vector for field destruction, including on unwind. The indexed version can start from owned parts without an additional lifetime token. |
| [Direct calls with cleanup](#direct-calls-with-cleanup) | **Passed in both modes across two crates**. The constructor calls the round trip directly. Two safe clients each reuse one vector, return it and recover both owned pairs. The test result has a transparent wrapper. |
| [Construction client](#construction-with-a-named-lifetime) | **Passed with unwind in two crates** using an interface derived by the driver from checked lemmas. The original single-crate caller passes with abort and fails on implicit drop with unwind. |
| [Direct safe caller](reborrow.rs) of both public methods | **Machine-checked in the fixed-parameter harness**. The caller lends allocator evidence for a child borrow, uses the public push proof's slot conversion and recovers both the receiver and the temporary token before pop. The caller's prototype checks both modeled unwinds with ordinary and scoped ownership. |
| [Exact round trip](round_trip.rs) | **Machine-checked in all six runs**. The four public checks include the safe caller's prototype. The two covariant runs check its functional proof on a private copy. The loan protects the prefix, tracks the displaced input and replacement, and preserves both buffer and length on normal return. |
| Exclusive borrowing on the original covariant declarations | **Machine-checked for scoped loans**. The consuming push and pop methods and a push through a mutable borrow of the view pass their safe prototype checks in both panic modes. The composed clients run with abort. |
| [Reusing a borrowed view](README.md#reusing-the-borrowed-view) | **Machine-checked**. A short borrow of the view supports an escaping slot for that same short lifetime. A safe client replaces the element and recovers the original view before pop. The outer caller derives the view's lifetime condition locally. |
| [Destructor unwind coverage](#destructor-unwind-coverage) | **Partial**. VeriFast can miss implicit destructor unwind. Rustc MIR limits the targets' exposure to a terminating second panic on cleanup. An explicit drop between two stores through the returned reference has a checked recovery path. |
| [Inlined control flow](#inlined-control-flow) | **Passed in the pinned builds**. Both methods have a checked bound for every potentially propagating unwind edge after inlining. This conclusion relies on the compiler output and comparison script. |
| Unwind paths | **Machine-checked with qualifications**. Push restores the old vector after input cleanup. Pop restores the shortened vector and permits leaking the last item on the modeled unwind path. Both modes check the body of `len`. The main unwind runs reuse only a checked scalar contract. |
| Refinement, byte identity, client proofs and negative tests | **Passed**. Six refinement checks cover both targets and the nine accessors. |
| [Zero-sized prefix conversion](#zero-sized-prefix-conversion) | **Passed with explicit preconditions** in both modes. One matching target sample suffices for arbitrary zero-sized prefixes. An owned client constructs the destination header and handles equal-layout empty buffers of any stride. The automatic whole-buffer result needs additional header and length facts. |
| [Nested replacement](#reborrowing-the-slot-for-replacement) | **Passed in both modes.** A shorter reborrow opens the inserted element for replacement and repays the exact storage fraction before the outer borrow ends. The public conversion works at the full receiver lifetime under the conditional backing interpretation. |
| [One-pass ordinary caller](#returning-the-ordinary-loan-in-one-pass) | **Passed in both modes.** One verification pass checks both public methods and a safe caller that returns its original loan and both values. The exact caller and public prototype establish the same permission for the entire return lifetime. The worker uses only this permission and a fraction of that lifetime token to access the element. The public push prototype still needs conditional backing. |
| [One slot contract](#one-slot-contract-for-both-callers) | **Passed in both modes.** The public prototype and the exact caller supply the same resources to push. Neither the prefix, the remaining spare slots nor the right to end the loan is available to the method. The public storage and variance conditions still apply. |
| [Loan returned by push](#returning-the-loan-from-push) | **Passed in both modes.** Push itself produces the exclusive loan with a record of the input. The public prototype gives up the record to allow arbitrary changes. The exact caller opens the loan, replaces the input and recovers the header after the loan ends. Public storage and variance conditions still apply. |
| [External reservation](#keeping-the-claim-across-both-calls) | **Passed in both modes.** A safe caller lends an ordinary vector for a push, replacement and pop. The lender keeps the claim throughout and proves repayment on return and both modeled unwind paths. No storage trade occurs at capacity. The slot stays within the call. |
| [Repayment](#recovering-a-hidden-storage-fraction) | **Passed in both modes.** A lender recovers the exact fraction and the whole updated vector after lending an ordinary mutable slot. The amount is hidden. A ghost record must still identify the loan. An arbitrary returned `Vec.own` hides that identity. |
| [Closed slot conversion](#converting-a-closed-slot-loan) | **Passed in both modes.** A loan containing the slot and conditional storage support yields a mutable reference without opening the loan. The exact client recovers the caller's fraction and the replacement. Funding expiring storage with bytes still requires a token. |
| [Returning the loan and both values](#returning-the-ordinary-loan-and-both-values) | **Passed in both modes.** A safe caller starts with an ordinary closed loan. It recovers the same reference and both inputs on return. It restores the parent loan on modeled unwind. The slot stays local. |
| [Storage for one operation](#checking-storage-for-one-operation) | **Passed in both modes.** A temporary view can use the full borrow for a full vector with expiring storage. The next operation must check the new length. Nonzero-sized insertion still needs storage coverage. |
| [Full postconditions](#recovering-the-full-vector-contracts) | **Passed in both modes.** The public prototypes reconstruct the original full-vector guarantees from the one-slot proofs. The caller checks exact contents on return and cleanup. The push prototype uses conditional backing. |
| [One-slot calls](#keeping-the-prefix-with-the-caller) | **Passed in both modes.** Each target uses the header and at most one element slot. A caller lends a temporary header with a shorter lifetime, keeps ordinary ownership of the original prefix, and recovers the Vec without any prefix conversion. |
| [Stored mutable references](#shortening-stored-mutable-references) | **Passed with explicit preconditions** in both modes. A by-value client checks layout, shortens each reference and checks the round trip. Optimized generic MIR selects the matching branch. Implicit conversion without stores remains open. |
| [By-value lifetime coercion](#by-value-covariance) | **Machine-checked with explicit preconditions** for `Vec<T, &'b A>` to `Vec<T, &'a A>` in both modes. A client starting with `Vec<T, A>` derives the share by borrowing its allocator. The [safe insertion client](#returning-a-slot-through-the-borrowed-allocator) returns an ordinary mutable slot for the full temporary borrow. Recovery passes in both modes, with a separate caller crate for unwind. |
| Covariant ownership transport and automatic translation of the type-outlives bound | **Blocked on the pinned setup** as described below. The unmodified covariant type interpretation does not verify end to end. |
| [Further targets](#further-targets-under-abort) | **Passed with abort only.** `from_raw_parts`, `from_nonnull`, `from_nonnull_in`, `set_len`, `truncate`, `swap_remove` and `remove`, with their helpers. Safe methods pass their prototype checks. The Global constructors use one audited allocator axiom. `swap_remove` and `remove` cut the panic path at a nested helper. Unwind paths are not checked. |
| Other Challenge 23 targets, constructor reachability for every possible state, other architectures, production destructor bodies and entire alloc crate | **Not attempted**. No production changes. |

| VeriFast run | Abort | Unwind |
| --- | ---: | ---: |
| Public methods and two safe callers, ordinary ownership, two extra tests and the further targets in abort only | 1,328 | 952 |
| Scoped token checks including two direct clients, indexed Vec, safe round trip and ownership witness | 1,683 | 1,788 |
| Covariant types, private copies including round trip, safe loan methods and additional scoped clients in abort only | 976 | 748 |

These are overlapping statement counts. The ordinary abort count includes
the [further targets](#further-targets-under-abort). Their RawVec helper
lemma `mul_zero` adds four statements to every run. Earlier, the covariant
unwind count rose from 715 to 744 when both method copies began calling
`inlined_limits`. Both public configurations use
the fixed-parameter harness. In the two [scoped public checks](guarded.py),
the unindexed receiver includes a lifetime token fraction. VeriFast proves
both prototypes without `-allow_assume` under that condition. The driver
checks that introducing the token leaves the Rust code unchanged. The
ordinary ownership check is still required because the stronger token
interpretation has no general proof of availability for all callers.

The scoped crates now also include a sibling [indexed module](index.rs).
Its receiver has a named allocator lifetime `'r`. The ghost ownership
condition is `lifetime_inclusion('r, lft_of_type::<A>())`.
The [generator](indexed.py) projects the six annotated Vec methods and
keeps the existing RawVec dependencies. It rejects changes to the Rust
methods after erasing annotations. For each panic mode, the run requires
execution and prototype checks for the six methods and the safe client,
four checked type rules, the slot and closure lemmas and execution of
the ownership witness. This separate declaration needs no stored token.
The unindexed target proof remains mandatory.

All four public runs check the body, return and safe prototype of
[`safe_reborrow`](README.md#direct-safe-caller). In the ordinary runs the client and
public push prototype use `finish_receiver` on failure or unwind and
`lend_slot` on success. In the scoped runs the client still uses these
lemmas while the public prototype uses [the second case](#direct-use-of-the-public-result). The driver requires both lemmas as well as
`end_child`, `lend_allocator` and `recover_allocator`.

In the ordinary run, `lend_slot` requires the allocation to cover its
lifetime parameter `k` only when the slot occupies bytes. It checks the
conversion to an exclusive slot borrow for that entire lifetime, including reconstruction
with an arbitrary later value. The caller supplies the bound for a child
of the original mutable borrow. It reclaims the temporary allocator token
when it ends the child, before opening the parent for pop. No assumption
or extra token in ordinary vector ownership is needed by this caller.
For nonzero-sized elements without static backing, the public prototype
still imports the allocator type bound for an externally chosen receiver
lifetime. The caller's argument requires control over when the child ends.

The [exact value test](README.md#exact-values-across-a-slot-loan) starts
from the same safe Rust signature. On the full branch it returns the
original input and `Some(replacement)` without popping. With spare capacity
it receives the slot at `p + n` and hides the header and the rest of the
buffer in the loan. The proof checks the old and new values through
`mem::replace` and loan recovery. It pops exactly the replacement.
The result on either branch owns both values. The proof preserves the
original initialized prefix and its ownership, both header fields,
the allocation identity, base and capacity. On success only the first
spare slot may change. It has no second ownership of the popped value.
Each run requires the caller body, `take_prefix` and `vec::retire_last`.
The four public runs also require this caller's safe prototype.

The two covariant runs use no
`-allow_assume` and add no fields to Vec or RawVec. They check all functional
preconditions and postconditions, including ownership of the elements.
The [generator](functional.py) gives each copy an explicit unsafe interface
in a temporary crate. The extra interface allows isolation of functional
obligations. Each copy must match its public method in runtime and, when
applicable, const-eval MIR after removing just the method name prefix.
All eleven method copies also undergo refinement in both panic modes.
For `round_trip`, the driver separately compares the entire MIR of the
safe caller and its private copy after removing the three `vf_` prefixes
on the definition and calls. The comparison covers both source versions
in both panic modes.
See [covariant body checks](README.md#covariant-body-checks) for the distinction
between these checks and safe abstraction.

The [borrowed view](loans.rs) contains a typed `&'b mut Vec<T, A>` and two
zero-sized markers. `Loan::pop` and `Loan::push` consume a full borrow of
the vector. Only a nonzero-sized element needs the view's storage
lifetime evidence. `Loan::push_borrowed`
takes `&'a mut Loan<'b, T, A>` and returns `Result<&'a mut T, T>`. VeriFast
derives the lifetime relation between `'a` and `'b` from the receiver type.
When the slot occupies bytes, the proof uses the view's bound for `'b` to
establish the corresponding bound for `'a`. The view needs no
extra lifetime token.
The driver checks all three bodies and prototypes, the Send and lifetime
shortening proofs, and the opening and closing lemmas for the nested borrow.

The abort pass requires eight [client and helper bodies](loan_clients.rs).
Three callers exercise a consuming view. One derives the bound by lifetime
intersection, one uses the [token splitting lemma](README.md#allocator-lifetime-token)
and `storage_loan` starts with the actual allocation lifetime.
A fourth caller, `reuse`, starts with ordinary vector resources and supplies a
view to `reuse_view` through `lend_and_reuse`. VeriFast also checks the safe
prototype of `reuse_view` with an arbitrary positive fraction of the parent
token. The client ends the slot loan, recovers the very same view and calls
`Loan::pop` on success. On failure it returns both input values. The outer
caller recovers the vector on both paths. Only the test type carries the
outer region explicitly. The ordinary public push prototype remains partial.

For the public methods the driver
requires the verbose `Verifying function` and `Function prototype implementation check`
events for **each** of `vec::Vec::<T, A>::pop` and
`vec::Vec::<T, A>::push_within_capacity`. The driver also requires an executed
return for each checked body. The selection covers
`Vec::{capacity, len, as_ptr, as_mut_ptr}`, `RawVec::{ptr, capacity}` and
`RawVecInner::{ptr, non_null, capacity}`. The [further targets](#further-targets-under-abort)
are required separately in the abort run. No other Challenge 23 body is claimed.
A missing name, unexpected return code or changed failure reason fails the run.

## Reproduction and measurements

The host was WSL2 Debian 13, x86_64-unknown-linux-gnu, LP64, Python 3.13.5, rustup
1.29.3. The workflow targets Ubuntu 24.04. A hosted Actions run was not performed.
The existing RawVec pin and [setup script](../../../setup-verifast-home) select
[VeriFast 26.10](https://github.com/verifast/verifast/releases/tag/26.10) and the
refinement checker in that same release. The tool binaries and their specifications
were unchanged. The Rust pin is `nightly-2026-09-25`, rustc 1.100.0-nightly
`f7575a9da8e4a4fca3b5668d5a2ea7476db44b3f` (2026-09-24), LLVM 23.1.1.

| Linux input | SHA-256 |
| --- | --- |
| Release tarball checked by setup | `5ad2a65997457fd5996a27f93107ef7e52c90c0d12b63b6e67f7acbc73e90efd` |
| `bin/verifast` | `9b7650ad3ab0dad3b8974ae9ba1c662ab2cd897ce1dd07215dedcbe460249ee1` |
| `bin/refinement-checker` | `b049c8d1b0bb350f77664e1c75c5a95966c5839984abc25c7cb629c0cba04d28` |
| LF Vec source | `3b1fccd8e0479a4102b062614adb7f02463001d536416fd9ef1568f1f7c0cecf` |
| LF RawVec source | `b8f2f10976bdcaa9c455c47303d67d2804db323a650ff90ccc26e56cd9b841b1` |

Run from the root of a Linux checkout. The baseline was reproduced first.

```bash
rustup toolchain install nightly-2026-09-25 --profile minimal --no-self-update
(
  export PATH="$PWD/verifast-proofs:$PATH"
  cd verifast-proofs/alloc/raw_vec/mod.rs
  time bash verify.sh
)
bash verifast-proofs/alloc/vec/mod.rs/verify.sh
time VF_VEC_JOBS=6 bash verifast-proofs/check-verifast-proofs.sh
```

The baseline completed in 11.404 s including release setup. RawVec checked 1,690
statements, two refinements and the diff. Its existing Redux run logged a possible
inconsistency after axiom instantiation in `RawVec::into_box`. The
[isolated diagnostic](#zero-sized-types-and-the-rawvec-warning) reproduces it.
It did not appear in the new Vec run. The integrated run also passed LinkedList
with 1,541 statements. Local Linux runs used an LF export of the repository proof
and library sources to match CI. The checkout's two CRLF source comparisons also
passed before staging. On Windows, `git hash-object` on each snapshot
also matched the corresponding `HEAD` blob after Git's normal conversion.
The staged Rust files for all six positive checks had the same combined
SHA-256 on both checkouts. Hashing the relative paths
and bytes in sorted path order within `proof`, `unwind`, `body_proof`,
`body_unwind`, `guarded` and `guarded_unwind` gave
`25f807164f23f5507ae2ea1b1345e7135f18a8007eff44f402c59845197ec2ef`.
No source was replaced in `library/`.

The following runs up to and including the inferred bounds run
preceded the addition of the inlined checks. They used 715 statements
in the covariant unwind proof and 53 negative proof checks.

The integrated Linux run exited 0 in **8 min 16.655 s** with a warm toolchain.
Its Vec part took **485.3 s** with **541,344 KiB** maximum child RSS.
Linux `getrusage(RUSAGE_CHILDREN)` reports the largest child process.
Concurrent memory across the entire process tree was not measured.
The Linux run and the Windows checkout run overlapped on the same WSL host.

A fresh Vec-only run from the Windows checkout under WSL also exited 0.
With `VF_VEC_JOBS=6 bash verifast-proofs/alloc/vec/mod.rs/verify.sh` the
driver took **487.2 s** with **544,156 KiB** maximum child RSS. Both
byte comparisons, the six statement counts, the body and prototype
checks, all 53 VeriFast mutations, rustc controls, six refinement checks
and the incompatible refinement rejection matched the Linux run.

The 2026-12-21 Vec rerun from the Windows checkout used
`VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/verify.sh` under WSL.
It took **481.5 s** with **546,224 KiB** maximum child RSS. The same six
positive statement counts, six refinements, 53 VeriFast rejections,
compiler controls and negative refinement passed. The new
[MIR checks](#destructor-unwind-coverage) also passed. Five additional
in-memory tests of the checker rejected an extra drop in pop, a missing
drop in push, the wrong input, an ordinary block and a changed unwind
target. These five tests checked the Python guard independently of the
53 VeriFast mutations. Run `bash repros/drop_edges.sh` from the Vec
proof directory to repeat those five checks.

I also reran both existing `verify.sh` scripts independently on the
Linux copy with a warm toolchain. LinkedList passed in 7.449 s with
1,541 statements and one refinement. RawVec passed in 5.919 s with
1,690 statements and two refinements. Both source comparisons passed.
RawVec repeated the [existing solver warning](#zero-sized-types-and-the-rawvec-warning).

A subsequent WSL run on 2026-12-21 used the same eight-worker Vec
command after adding the [inferred bounds check](#negative-tests).
It took **383.9 s** with **548,684 KiB** maximum child RSS alongside
the borrowed index checks. Both byte comparisons, all six proof and
refinement configurations, compiler checks, 53 VeriFast rejections and
the negative refinement passed.

The next Vec run on 2026-12-21 included the inlined checks.
The same eight-worker command took **396.2 s** with **542,120 KiB** maximum child RSS.
Both snapshots matched. All six VeriFast runs, both existing compiler
controls, all six refinements, 55 negative proof checks and the negative
refinement passed. The covariant unwind proof ran for 25.4 s.
Four extra rustc invocations checked the inlined bodies in 3.9–4.8 s
each. Three more compiled the negative controls in 4.1–4.3 s each.
After an output-only fix for interleaved worker messages, I repeated
all seven compiler checks. Their results matched.

The latest eight-worker Vec run on 2026-12-21 took **397.6 s** with
**542,376 KiB** maximum child RSS on the shared checkout. The
[receiver lifetime](#checking-the-receiver-lifetime) checks passed.
Both snapshots matched. All six proof and refinement configurations
passed, with the same statement counts and the same 55 intended
VeriFast failures. The two compiler diagnostics, six inlined MIR
rejections, four witness rejections and the incompatible refinement
were all confirmed. The timings below refer to the earlier integrated
run with six workers.

| Step in the integrated Vec run | Wall time |
| --- | --- |
| Public methods, two safe callers and two functional harnesses with abort | 24.5 s |
| Public methods and both safe callers with unwind | 26.4 s |
| Scoped public methods, callers, indexed Vec and witness with abort and unwind | 27.5 s and 27.6 s |
| Covariant bodies, round trip and borrowed view with abort, including scoped clients | 25.5 s |
| Covariant bodies, round trip and borrowed view with unwind | 26.1 s |
| Rustc MIR and borrow checks | 2.3–3.0 s per invocation |
| Abort refinements, plain, fixed and with private copies | 56.2 s, 57.6 s and 56.8 s |
| Unwind refinements, plain, fixed and with private copies | 57.6 s, 59.1 s and 56.7 s |
| Five isolated storage lemma mutations | 0.2 s each |
| Nine implementation mutations, thirty-eight other proof mutations and one dependency mutation | 30.1–36.9 s each |
| Negative refinement | 45.9 s |

The default is two concurrent checks. This run used `VF_VEC_JOBS=6` on
the local machine. This optional setting controls the worker count. Each
mutation still uses a separate directory and must match its own verifier
diagnostic.

The matching digest above checks the Windows staging separately. The
[construction](#construction-with-a-named-lifetime),
[closed borrow](#calling-with-a-closed-borrow),
[forwarding](#forwarding-the-reference),
[tracked loan](#tracking-the-inserted-value-through-one-loan),
[direct calls](#direct-calls-with-cleanup),
[temporary loan](#lending-from-an-ordinary-borrow-twice),
[single-crate forwarding](#forwarding-in-one-crate),
[single-crate destructor](#single-crate-destructor-client),
[returning caller](#returning-both-values-in-one-crate),
[conditional storage](#conditional-storage-support),
[scoped storage](#scoped-storage-on-an-existing-vector) and
[returned slot](#returning-the-protected-slot) checks also ran from the
Windows checkout under WSL. The timings above refer to the full Linux run. From
PowerShell the main command and the separate checks are

```powershell
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/verify.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/receiver.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/covary.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/closed.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/forward.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/lend.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/local.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/drop_edges.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/cast.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/transport.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/zero_transport.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/refs.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/frame.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/partition.sh
wsl.exe -d Debian -- env TMPDIR=/var/tmp VF_VEC_JOBS=16 bash verifast-proofs/alloc/vec/mod.rs/repros/paired_slot.sh
wsl.exe -d Debian -- env TMPDIR=/var/tmp VF_VEC_JOBS=16 bash verifast-proofs/alloc/vec/mod.rs/repros/scoped_slot.sh
wsl.exe -d Debian -- env TMPDIR=/var/tmp VF_VEC_JOBS=16 bash verifast-proofs/alloc/vec/mod.rs/repros/segment.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=16 bash verifast-proofs/alloc/vec/mod.rs/repros/handoff.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=16 bash verifast-proofs/alloc/vec/mod.rs/repros/prepaid.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/deposit.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/closed_slot.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/scoped_entry.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/entry.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/tracked.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/backing.sh
wsl.exe -d Debian -- env VF_VEC_JOBS=8 bash verifast-proofs/alloc/vec/mod.rs/repros/elided.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/pending.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/returning.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/variance_loans.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/direct_drop.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/construct.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/storage.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/deferred.sh
wsl.exe -d Debian -- bash verifast-proofs/alloc/vec/mod.rs/repros/deferred_refine.sh
```

The following commands show the six proof configurations and the refinement
matrix inside the driver's temporary workspace. The one-command entry point above
creates the trees. The driver exports MIR with `rustc +nightly-2026-09-25`
using the corresponding flags, `-Zunpretty=mir --crate-type=lib lib.rs` in each
tree. `fixed` is the production copy with the same marker and clients as `proof`.
Each mutation uses its corresponding prover configuration without verbose logging.

```bash
abort='--edition 2024 -Awarnings -C panic=abort'
unwind='--edition 2024 -Awarnings -C panic=unwind'
verifast -skip_specless_fns -ignore_unwind_paths -allow_assume -rustc_args "$abort" -verbose 1 proof/lib.rs
verifast -skip_specless_fns -ignore_unwind_paths -rustc_args "$abort" -verbose 1 body_proof/lib.rs
verifast -skip_specless_fns -ignore_unwind_paths -rustc_args "$abort" -verbose 1 guarded/lib.rs
# The driver copies the checked scalar contract into maximum.rsspec.
verifast -skip_specless_fns -extern_spec vec=maximum.rsspec -rustc_args "$unwind" -verbose 1 guarded_unwind/lib.rs
verifast -skip_specless_fns -allow_assume -extern_spec vec=maximum.rsspec -rustc_args "$unwind" -verbose 1 unwind/lib.rs
verifast -skip_specless_fns -extern_spec vec=maximum.rsspec -rustc_args "$unwind" -verbose 1 body_unwind/lib.rs
for args in "$abort" "$unwind"; do
  refinement-checker --verbose 1 --rustc-args "$args" original/lib.rs verified/lib.rs
  refinement-checker --verbose 1 --rustc-args "$args" fixed/lib.rs proof/lib.rs
  refinement-checker --verbose 1 --rustc-args "$args" body_original/lib.rs body_proof/lib.rs
done
```

## Negative tests

Each of the nine implementation mutants changes one executable fragment in a copy. The harness requires an
error from the intended VeriFast obligation and a note naming the method.
An ordinary rustc, parse, snapshot, refinement or process failure cannot satisfy
that test. All nine were rejected.

| Method | Mutation | Observed distinguishing evidence |
| --- | --- | --- |
| pop | Delete decrement | Cannot establish `assert_unchecked` |
| pop | Read base instead of last | Missing typed `points_to<T>(base, ...)` |
| pop | Return `None` after the read | `Option::None` cannot equal the required `Some`. `ManuallyDrop` keeps the mutant from failing first on an unrelated drop. |
| pop | Disable empty check | Possible subtraction underflow |
| push | Make capacity guard false | Cannot establish `n < cap` |
| push | Delete `ptr::write` | Cannot turn a possibly `none` slot into an initialized one |
| push | Increase length by two | Possible addition overflow |
| push | Write to `end.sub(1)` | Pointer may be out of bounds |
| push | Return a reference at the base | Cannot prove `Result::Ok(p + n)` |

Two further mutants delete just the `restore_header` step in one target's
`unwinding` arm. Both fail the corresponding safe prototype check with a missing
`points_to<raw_vec::RawVec<T, A>>` resource. This tests that the new branches
are actually used. A third proof mutant asserts `replacement == value` in the
inverse borrow conversion. It fails in the shared `vec::lend_slot` lemma with
`Assertion might not hold`. The caller really can change the slot.

A separate dependency mutant uses `<` in the production `<=` comparison of
`Vec::len`. With unwinding enabled and no `-allow_assume`, VeriFast fails to
establish the strict bound at `intrinsics::assume` in the private covariant
copy. This checks that the imported scalar still permits the equality case.

Two proof mutants try to use the receiver while the client has the
returned slot open. Both fail inside `loans::replace_then_pop` on the covariant
declarations, with no `-allow_assume`.

| Mutant | Failed obligation |
| --- | --- |
| `simultaneous_header` | Claiming `*x` needs the missing `points_to<vec::Vec<T, A>>` chunk. |
| `early_recovery` | Calling `borrow_end` needs a `lifetime_dead_token` for the intersection of the function lifetime and the local lifetime. |

Two controls cover the allocator lifetime token.

* `missing_inclusion` splits both borrows and converts the token to a
  fractional borrow. It omits only the derivation of the inclusion. VeriFast cannot establish
  `lifetime_inclusion(k, lft_of_type(A_typeid))` in the scoped version
  of `vec::lend_slot`.
* `missing_token` deletes the successful trade back in `token_then_pop`.
  The function cannot return the required `lifetime_token(func_lft)`.

Two more controls check the indexed public proof with abort.

* `no_index` deletes the pure lifetime relation from indexed ownership.
  The push prototype fails at transitivity because it cannot show
  `lifetime_inclusion(lft_of('r_typeid), lft_of_type(A_typeid))`.
* `fresh_index` names a fresh lifetime instead of the allocator type
  lifetime in `indexed::witness`. Even with the fresh token, VeriFast
  cannot establish that the allocator outlives that region.

Two further controls check the direct safe caller with unwinding enabled.

* `early_parent` demands `full_borrow('a, receiver)` just before replacing
  the element. In the scoped configuration VeriFast reports that the
  parent borrow is missing in the body of `reborrow::safe_reborrow`.
* `lost_parent` removes `end_child` on push unwind in the ordinary
  configuration. VeriFast reports a missing parent `full_borrow` of
  `Vec_full_borrow_content` in the client's prototype check.

Four additional controls check the allocator loan with unwind enabled.
The first two use ordinary ownership and the last two use the scoped
configuration. Each requires a diagnostic in `reborrow::safe_reborrow`.

| Mutant | Failed obligation |
| --- | --- |
| `unfunded_child` | Without the temporary loan, transitivity fails just before `lend_slot`. The caller cannot show that the allocator type outlives `k`. |
| `parent_loan` | Lending for `'a` implies the child bound, but ending the child gives no `lifetime_dead_token` for `'a`. |
| `live_allocator` | Attempting recovery before ending the child requires a missing `lifetime_dead_token(k)`. |
| `lost_allocator` | Omitting recovery leaves the proof short of the full `lifetime_token(func_lft)` at function exit. |

For these tests the runner removes the whole loan in `unfunded_child`
and moves the recovery in `live_allocator`. An earlier version removed
only issuance and inserted an extra recovery. Both versions failed on
the same intended obligations. The integrated timings include all four controls.

The three nested borrow controls run on the original covariant declarations
without `-allow_assume`.

| Mutant | Failed obligation |
| --- | --- |
| `escape_view` | With unwind enabled, the prototype of `push_borrowed` cannot prove the reverse inclusion from the entire outer lifetime to the shorter receiver borrow. |
| `missing_view_bound` | With unwind enabled, omitting transitivity in `open_view` leaves the required inclusion unproved for nonzero-sized slots. |
| `overlap_view` | With abort, `reuse_view` cannot produce the outer `full_borrow` of `loans::contents` while the slot is open. |

Four controls check the exact round trip with unwind enabled and without
`-allow_assume`. The first pair uses the covariant copy and the second
uses the scoped public methods.

| Mutant | Failed obligation |
| --- | --- |
| `stale_value` | Recording the original value after replacement fails when closing the slot. VeriFast cannot prove `value == replacement`. |
| `live_recovery` | Ending the borrow before the local lifetime dies requires a missing `lifetime_dead_token` for the intersection. |
| `live_header` | Claiming `*x` while using the slot requires the missing `points_to<vec::Vec<T, A>>`. |
| `wrong_pop` | The pop result cannot be proved equal to `Some(value)` for arbitrary replacements. |

Eight more controls check the [direct result](#direct-use-of-the-public-result).
They run in `guarded_unwind` without `-allow_assume`. The driver requires
the first error, a source excerpt and the failing function to match.

| Mutant | Failed obligation |
| --- | --- |
| `slot_whole_loan` | The child alone need not fit in the allocation for a successful nonzero-sized push. |
| `slot_whole_call` | The entire call need not fit inside the child loan. |
| `slot_live_parent` | The caller lacks the vector header while holding the reference. |
| `slot_no_split` | Splitting the receiver without deriving the inclusion leaves the allocator bound unproved. |
| `slot_no_conversion` | The allocation-protected slot alone cannot supply an ordinary full borrow on success. |
| `slot_open_error` | Without closing the unchanged vector on `Err`, push cannot return the lifetime fraction. |
| `slot_missing_child` | Omitting the split of the access token leaves the child token missing at `end_child`. |
| `slot_retained_header` | Push cannot retain the header once it has given the loan to `defer_slot`. |

[Eight additional checks](#zero-sized-slot-loans) cover the zero-sized
case and [five](#storage-lifetime) cover storage lifetimes. The automated
suite includes [two arithmetic checks](#inlined-control-flow) and
requires **55 VeriFast rejections** across nine implementation
mutations, forty-five proof mutations and one dependency mutation.
Rust compiler, MIR comparison and refinement controls are counted separately.

Additional diagnostics used temporary copies outside that count.
Deleting a single carriage return from either Windows snapshot stopped
the driver at the stale source check, before normalization. Moving the
sole imported lifetime bound outside its two guards failed the scope
check. Running `update.sh` in an isolated copy with unchanged inputs
preserved all proof files byte for byte.

I changed a return instruction in each indexed MIR block in isolation.
The comparator rejected all 22 changed blocks, including the eight
const-evaluation blocks across the two panic modes. This tests the
comparison in the driver independently of the VeriFast mutations.

In `guarded_unwind/round_trip.rs`, removing `vec::restore_header(x, 1, v0)`
on push unwind left the safe prototype without a RawVec field permission.
Removing `vec::retire_last` on pop unwind instead left it without
`array_at_lft` for the shorter prefix. Each change was checked separately.

In three further unwind checks, separate assertions immediately after
`vec::lend_slot(k, t, x, id, p, n)` in `safe_reborrow` failed with missing
resources. The ordinary run rejected both `<T>.own(t, value)` and
`points_to_at_lft(id.lft, slot, value)`. The scoped run rejected
`*x |-> ?header`. The client has the exclusive borrow handle and must
open it to get the slot. These checks cover direct access to the header,
storage and element ownership independently.

Removing the trade back on `Err` in `token_then_pop` lost the function
lifetime token. In the scoped direct caller with abort, asserting inclusion
of `'a` in the allocator lifetime immediately after proving inclusion of
the slot lifetime failed at that assertion. In the scoped unwind run,
deleting `restore_header(r, 1/2, shorter)` on pop unwind failed the caller's
prototype check with a missing `points_to<raw_vec::RawVec<T, A>>`.
Removing `vec::retire_last` in the ordinary unwind variant instead left
that prototype without the shorter `array_at_lft` prefix.

Five further diagnostics individually removed steps from the nested proof.
Deleting `full_borrow_unnest` left `open_view` without the borrow at the
intersection. Removing `restore_header` in the `push_borrowed` unwind proof
lost the RawVec field. Removing `finish` from its `Err` proof lost the
receiver token. In `reuse_view`, removing the corresponding step on `Err`
lost the inner lifetime token, and removing it after pop lost the parent
token. For those last two tests, deleting just the lemma call initially
left an empty annotation that failed to parse. Removing the complete
annotation produced the reported resource failures.

Rustc checks a type-only `A: 'a` witness inside the covariant push method. The
argument is the method's own lifetime. The selected MIR is unchanged. The
[safe Rust client](repros/borrow.rs) replaces the inserted value and then pops it.
One negative compilation requires both E0310 for `A: 'static` and E0499 for a
second mutable use of the vector before the last use of the slot reference.
This checks compiler behavior at the boundary. It does not derive the lifetime
fact in separation logic.

In an isolated copy using the original Vec declaration the driver now
asks pinned rustc to report its **inferred outlives bounds** on three
temporary tuple structs. The field types have no explicit outlives
clauses. The test attribute `rustc_dump_inferred_outlives` intentionally
reports errors. The runner matches the JSON diagnostic kind, source
file, declaration and full list of inferred notes.

| Fields | Compiler result |
| --- | --- |
| `&'a mut Vec<T, A>` | `A: 'a`, `T: 'a` |
| `&'a mut Vec<T>`, separate `A` | `T: 'a` only |
| `&'a mut Vec<T, &'r A>` | `'r: 'a`, `A: 'a`, `A: 'r`, `T: 'a` |

These checks distinguish the ordinary receiver, a type outside the
borrow and a nested allocator reference. No diagnostic is imported as
a VeriFast lemma. The ordinary prototype retains its one local assumption.
In a separate test I altered the captured JSON in memory. The checker
rejected a missing allocator bound, a change to `'static`, an incorrect
source file and an unrelated compiler error.

Separately, a fresh covariant copy increments by two. The refinement checker reports
the operands `USizeValue 8 1` and `USizeValue 8 2` unequal **in push**. These are
regression checks. Consistency of the entire logic remains trusted.

## Direct use of the public result

The [main check](check.py) now verifies two safe Rust callers on a
single public `Vec::push_within_capacity` body. The [contract generator](direct.py)
retains its Rust tokens and adds a ghost choice. Both alternatives
consume the same input value, header and storage. The proof checks
the body for either choice. The original exact postcondition is the
`values` case. The `reference` case also takes the closing permission
for a borrow of the vector. The caller chooses the access lifetime
inside that loan, with an allocation bound only for a successful write
of a nonzero-sized element.

The public prototype chooses the full receiver lifetime for both
regions. [`split_receiver`](split.rs) separates the scoped token and
ordinary storage before the call. Its inverse accepts any later vector
with the ordinary invariant and the same fraction of the token.
`split_allocator_loan` proves the required inclusion from that fraction.
On success `defer_slot` hides the rest of the vector behind a second
inverse that accepts a replacement. The body shortens the slot borrow
and converts it to the ordinary full borrow at the exact result address.
On failure it closes the unmodified borrow. On unwind the prototype
recovers the split header and closes the receiver.

The [client](direct.rs) takes a transparent `Loan` with one mutable Vec
reference and phantom markers. Its ownership requires only a full borrow
of the ordinary header, Vec predicate, initialized prefix, element
ownership and spare capacity. Construction through `from_borrow` takes
that borrow as an explicit unsafe precondition. The two safe clients
take the view by value. The checked constructor, Send rule and
lifetime-shortening rule are required in both runs. The client makes
a child reborrow and intersects its lifetime with the current call.
The two projections prove the child and allocator bounds. The caller
does not borrow a token for the allocator or pass a `Permit`.
The success branch uses `mem::replace` through the returned reference.
After closing it and ending the child, the caller can open the original
borrow and call public pop. The full branch returns both inputs.

`use_reference` checks the ordinary reference. `use_values` checks the
same compiled operations with the exact prefix, slot, spare and value
proof. The script compares the entire MIR after renaming just the
function. These are separate client proofs. Neither one receives
overlapping permissions. Both use a local `Some(value)` until the first
call. Moving `value` directly after the ghost setup left a dead cleanup
block in the pinned translation. Taking and unwrapping the known `Some`
leaves an empty option to clean up and keeps dead-code checking enabled.
The three cleanup drops in the unwind MIR account for the empty option,
the pending replacement during push and the displaced value during pop.

This proof covers a locally chosen access interval. An ordinary
`&'a mut Vec<T, A>` can outlive that interval. Applying this same argument
to the whole incoming lifetime would require the missing type-outlives
fact. Neither the scoped token nor the fixed-parameter declaration has
been removed from the public safe-abstraction check.

## Calling with a closed borrow

The [supplemental driver](repros/closed.py) checks a second interface to
the two public bodies. The [client](repros/closed_client.rs) can pass a
closed child borrow directly to `x.push_within_capacity(value)`. The client
has no executable setup before this call. With spare capacity it uses
`mem::replace` through the returned reference, recovers the original
borrow and calls `x.pop()`. A full vector returns the input and the unused
replacement. The exact-value proof remains part of the main suite.

From the Linux proof directory after setup, use the following command.
The worker count defaults to two.

```bash
VF_VEC_JOBS=8 bash repros/closed.sh
```

### Proof boundary

The [receiver conversion](repros/closed_lemmas.rs) uses `full_borrow_implies`
with two proved implications. It converts a full borrow of the generated
ordinary `Vec_full_borrow_content` into a full borrow of `slot::contents`
at the **same arbitrary lifetime**. The first direction opens the ordinary
ownership predicate and joins the header fields. The reverse direction
can accept any vector satisfying the packed contents predicate, including
a changed length, allocation and prefix. Neither direction needs a
lifetime token or a premise about the allocator. This result is an
equivalence of the two ways of packing the ordinary resources. It
provides no allocator lifetime inclusion.

The functional precondition of push has only the thread token, owned
input, closed ordinary borrow and a fraction of its lifetime token.
On `Err` the postcondition returns that fraction and the original value
with ownership. On `Ok` it returns the fraction and `held<T, A>` at the
actual result address. This predicate contains an exclusive loan of
the slot at the allocation lifetime and the inclusion from the allocator
type lifetime to that storage lifetime. `defer_slot` checks the inverse
with an arbitrary later replacement. No header or prefix permission
returns with the slot.

The client chooses the access lifetime **after** push succeeds. This
avoids the local `Option`, `take` and `unwrap` used in the main two-contract
check. `grant` first shortens the slot loan. A zero-sized element uses
`lend_zst`. For an element occupying bytes, the client can use the
intersection of its call and the child. This fits in both the child and
the allocator lifetime. On return from replacement it closes the slot
and gets both token fractions back. Ending the child gives access to
the parent. Pop consumes and returns packed ordinary contents, so the
client can close the parent without opening the vector's representation.

The two methods' unwind postconditions still expose the split header
and storage needed for recovery. The driver takes those same clauses
as inputs to `unwind_push` and `unwind_pop`. The first lemma restores
the unchanged header and finishes the child. The second restores
the shortened header and retires the last slot. The client recovery
lemma handles the two states, ends the child if necessary and returns
the original parent borrow and token fraction. The client body and its
prototype never manipulate the fields or arrays themselves. As in the
main check, the modeled pop unwind permits loss of the removed element.

### Verification matrix

| Run | Receiver and target selection | Abort | Unwind |
| --- | --- | ---: | ---: |
| `ordinary` | Fixed parameters, ordinary ownership, both public bodies and prototypes, plain safe caller | 843 | 848 |
| `scoped` | Fixed parameters, scoped token, both public bodies and prototypes, plain safe caller | 850 | 855 |
| `independent` | Fixed parameters, ordinary ownership, private push body and public pop with its prototype, safe client with an explicit unsafe call to the checked copy | 828 | 833 |
| `view` | Original covariant declarations, private method and accessor copies, safe client taking the ordinary borrowed view | 627 | 625 |

The figures are overlapping VeriFast statement counts. All runs check the
safe client's prototype and body, the nine required accessors, the slot
and recovery lemmas and the two method bodies indicated above. The
`ordinary` public push prototype uses the same conditional Rust premise
as the main proof when a nonzero-sized slot with expiring storage must
cover the entire receiver lifetime. The driver checks the position and
count of that assumption. The other three configurations run without
`-allow_assume`. In particular, `independent` checks the ordinary
receiver conversion, functional push contract, safe client and unwind
recovery without importing the public prototype. Its private copy has
the same functional proof with the separate safety block removed.
The `view` client uses a transparent reference and two phantom markers.
The earlier coverage limits for by-value covariance still apply.

The script compiles both new clients and `round_trip` against the
production Vec and RawVec snapshots. After changing only the function
name, the printed MIR of the plain client equals that of the main
exact-value client in both panic modes. Both have two unwind cleanup
drops. The other comparisons normalize only the checked private method
names where used. All eight refinements compare the public methods,
the nine accessors and any selected private copies against corresponding
production projections. They check inlining of the scalar helper. These
checks do not identify fixed-parameter ownership with arbitrary Rust
covariance or equate the two specifications logically.

All eight proofs and eight refinements passed on the Linux workspace
and again from the Windows checkout under WSL. With eight workers the
supplemental runner took 201.2 seconds under WSL, including the negative
tests. The largest child process used 611,376 KiB of resident memory.
Both snapshots matched production byte for byte. A separate Linux run
of the eight proofs at `-verbose 10` confirmed selection of both target
bodies, the client and the recovery rules. The logs contained no
inconsistency warning and no mention of `MaybeUninit` outside the
function ranking data. See the [RawVec warning](#zero-sized-types-and-the-rawvec-warning)
for the scope of this check.

### Expected failures

The [controls](repros/closed.py) run with unwind enabled and without
`-allow_assume`. The driver checks the first error, a source excerpt and
the function or prototype under verification. These fifteen controls
are separate from the 55 main mutations.

| Change | Observed failure |
| --- | --- |
| Remove transitivity in `grant` | Cannot prove that the access lifetime fits in the storage lifetime |
| Leave the vector open on `Err` | Missing receiver token fraction |
| Retain the header after handing over the slot | Missing vector points-to in public push |
| Omit receiver closure in `unwind_push` | Missing lifetime fraction |
| Omit retirement in `unwind_pop` | Missing initialized array of length `n - 1` |
| Omit ownership in the reverse receiver conversion | Missing ordinary `Vec_own` |
| Grant access for the entire child | Cannot establish the allocator inclusion for a nonzero-sized slot |
| Grant access for the entire call | Cannot establish inclusion in the child |
| Ask for the vector while using the reference | Missing vector points-to |
| Omit push recovery in the client | Missing child token at `end_child` |
| Omit pop recovery in the client | Missing packed contents at `close_full_borrow` |
| Omit the token split after replacement | Missing child token |
| Use the protected slot without `grant` | Missing ordinary exclusive slot borrow |
| Read the header directly after pop | Only the packed contents are available |
| Replace the ordinary allocator premise with an assertion | The public push prototype cannot prove `lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))` |

## Forwarding the reference

After setup, run `VF_VEC_JOBS=8 bash repros/forward.sh` from the Vec proof
directory. The [driver](repros/forward.py) stages the full modules with
the fixed-parameter marker and scoped ownership. All new checks run
without `-allow_assume`. Setup also prepares the separate ordinary proof
and reports its conditional assumption. That proof is outside these runs.

### What crosses the call boundary

The [forwarder](repros/forward.rs) takes only `&'a mut Vec<T, A>` and `T`.
It directly returns the public call's `Result<&'a mut T, T>`. The driver
copies the public push contract and safety proof into the forwarder,
adapting names. Both bodies and both safe prototypes are checked.

* `pack_receiver` opens the scoped receiver, identifies its allocator
  token fraction and puts that exact amount under a closed borrow with
  the ordinary vector. Its inverse accepts arbitrary valid new contents.
  The functional precondition binds the amount and names the method lifetime
  `'a`. It requires no separate allocator inclusion.
* Push separates the token loan from the vector. The fractional borrow
  rule now proves that `'a` fits in the allocator type lifetime. On
  success `grant` supplies `full_borrow('a, <T>.full_borrow_content(...))`
  at the returned address. The caller needs no subsequent conversion.
  The inverse accepts an arbitrary later replacement. On failure push
  closes the unchanged vector and returns the original owned input.
* `run` lends a fraction of its parent token for a fresh child and proves
  the child fits in the parent. It lends the vector and an exact fraction
  of the allocator token for the same child. `let_lft` names the child
  for the call to `forward` and reserves half its token. On success
  `mem::replace` uses the other half. The scope ends before `finish`
  ends the child and recovers the parent token, vector and allocator
  fraction. Only then can `run` call pop. On `Err` it keeps the unused
  replacement and skips pop.
* A modeled push unwind needs both child token halves to recover the
  loans. A pop unwind needs the shortened vector and retirement of the
  last slot. The [same cleanup lemmas](repros/closed_lemmas.rs) handle
  the split header. The earlier qualification about a possible leak
  of the removed item on modeled pop unwind remains.

The caller uses three local `Option<T>` values to move non-Copy values
through the ghost scope. The pinned [Option specifications](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L1553-L1577)
give the old value on `take` and require `None` for an `unwrap` unwind.
Both unwraps operate on known `Some` values. This check covers ownership
and borrowing. The main round trip separately checks the exact values.

### Supplying the fractions

The external caller starts with ordinary storage. The driver takes
`ordinary` directly from the unguarded `Vec.own` definition. Given half
of the call token, `enter` trades a quarter for the receiver lifetime
and a quarter for the allocator type lifetime. Both inclusions follow
from the caller's function lifetime. `success` and `failure` restore
ordinary storage and repay both trades. These three entailments use the
functional clauses of `run` and are checked in the provider.

The [external client](repros/storage_client.rs) is reused with the new
provider names and an ownership contract for the answer. Its safe entry
takes a local view whose ownership is just a full borrow of ordinary
contents. The explicit unsafe interfaces take `&mut Vec` directly and
check repeated use, including both drops of the first answer. The
interface relies on the driver matching the checked clauses across
crates. The outer caller needs the child to end before it returns.
This leaves the original unguarded prototype's full-lifetime problem
open for nonzero-sized slots without static backing.

### Checks and measurements

The Windows checkout run under WSL took **121.5 seconds** with eight
workers. Maximum child RSS was **612,112 KiB**. Both byte comparisons
passed. VeriFast checked 915 statements with abort, 919 with unwind
and 70 in the external caller with unwind. The provider totals overlap.
A separate `-verbose 10` run on the Linux workspace confirmed selection
of both public bodies, their prototype checks, both safe clients and
the recovery lemmas. There was no inconsistency warning or mention
of `MaybeUninit` outside function ranking data.

The printed MIR of the forwarder and its client matched their versions
on the production declarations in both modes. All eleven selected
methods matched the scoped input, including const-evaluation bodies
where applicable. The two refinements cover the public methods and
accessors within the fixed-parameter representation. Neither comparison
proves covariance.

The 14 provider mutations and four caller mutations run with unwind
enabled. Each requires the first error, a source excerpt and the expected
function. These counts are separate from the main and closed checks.

| Change | Failure |
| --- | --- |
| Keep the fractional loan but omit its inclusion rule | Missing allocator inclusion at `grant` |
| Omit `grant` or forward for `'static` | Missing exclusive slot borrow or static token |
| Halve the recorded fraction in the prototype or client | Closed borrow for that amount is missing |
| Omit the parent inclusion | Cannot establish the child fits in the parent |
| Read the vector or end the child during replacement | Missing header or whole child token |
| Omit child death or parent token recovery | Missing dead token or original token fraction |
| Omit push or pop recovery | Missing child fraction or packed vector |
| Omit allocator repayment or the unwind conversion | Missing half call token or parent fraction |
| Withhold storage or the call token on either exit from the external interface | The caller cannot restore ordinary storage or return its function token |

## Forwarding in one crate

Run `VF_VEC_JOBS=8 bash repros/local.sh` from the Vec proof directory
after setup. This [supplemental proof](repros/local.py) checks the caller
and the two target bodies in the same crate. No exported caller contract
or allocator token trade is needed. The unwind runs import only the
previously checked scalar contract. Setup prints the assumption in the
separate main proof. All six runs here audit the staged annotations and
run without `-allow_assume`.

### Why the caller can use the reference

Push takes a closed ordinary vector borrow for a ghost lifetime `loan`
and a fraction of its token. Its explicit Rust lifetime `'a` must fit in
`loan`. For nonzero-sized elements this functional contract also asks
that `'a` fit in the allocator type lifetime. These are sufficient
conditions chosen before inspecting capacity or backing storage.
The main public proof needs the type premise only on success with a
nonzero-sized slot and no static backing.

On success the [checked inverse](direct.py) accepts any valid replacement.
The [grant lemma](repros/closed_lemmas.rs) shortens the slot loan inside
push. It returns `full_borrow('a, <T>.full_borrow_content(...))` at the
actual result address. On failure the method restores the unchanged
borrow and returns the original owned input. The [forwarder](repros/forward.rs)
takes the same contract and returns the whole `Result<&'a mut T, T>`.
The caller needs no additional conversion after the forwarder returns.

* [`exchange`](repros/local.rs) takes the ordinary vector borrow, its
  token fraction, the thread token and both owned inputs. It instantiates
  the forwarder's `'a` with its own `func_lft`. The pinned
  [function entry rules](https://github.com/verifast/verifast/blob/26.10/src/verifast.ml#L3355-L3376)
  put `func_lft` inside both the incoming vector lifetime and the type
  lifetime of `A`. This justifies both conditions even for expiring
  storage. [`let_lft`](https://github.com/verifast/verifast/blob/26.10/src/verifast.ml#L2631-L2665)
  reserves half of the call token. The other half opens the returned
  reference for `mem::replace`. The caller closes the slot and discards
  the closed handle. The lender keeps the end token.
* `use_plain` lends the vector for a child lifetime. Naming that child
  reserves half of the available fraction `q`. The other half goes to
  `exchange`. After the call the lender reunites the fractions and ends
  the child to recover the parent. The code calls pop when the replacement
  was used and returns the unused replacement otherwise. This proof
  establishes ownership and exclusive access. The [main round trip](round_trip.rs) separately proves the identities of the two values.
* On push unwind the recovery lemma uses the closing permission for
  `q/2` and the reserved half to end the child. On pop unwind the child
  has already ended. Recovery restores the shortened vector and retires
  the last slot, with the same possible loss of the removed element as
  in the main proof. The clients use `Option::take` and `unwrap` on known
  `Some` values to move non-Copy results across lifetime scopes. In
  `exchange`, initializing the output to `None` before the scope gives it
  defined contents on push unwind. The dead-code check stays enabled.

### Selection and measurements

| Run | Checked methods and callers | Abort | Unwind |
| --- | --- | ---: | ---: |
| `scoped` | Fixed parameters, both public bodies and prototypes, safe forwarder and safe callers. The outer caller takes an ordinary `Loan`. | 956 | 960 |
| `independent` | Fixed parameters, ordinary `&mut Vec`, private push and forwarder, public pop and both safe callers | 889 | 893 |
| `view` | Original covariant declarations, private method and accessor copies, private forwarder, two safe callers on the ordinary `Loan` | 696 | 693 |

Counts are overlapping verified statements. The private forwarders
and the method copies have explicit preconditions and checked bodies.
The `view` run also checks `pass_child`. Passing a view at a block-local
lifetime directly to `exchange` reproduced the pinned unbound type
identifier diagnostic described in [the earlier slot proof](#returning-the-protected-slot).
The adapter takes a named lifetime and constructs the view. Its contract
comes from `exchange` and both exits are checked. The view permits
shortening the reference lifetime. By-value covariance remains open.

The public push and forwarder prototypes in `scoped` use `split_receiver`
to derive the allocator inclusion from stronger ownership. The ordinary
caller's local choice of lifetime works independently of this prototype.
It cannot justify a reference escaping for the entire lifetime of
an arbitrary pre-existing borrow. The `parent` mutation isolates this
remaining gap.

The Windows checkout run under WSL took **163.5 seconds** with eight
workers. Maximum child RSS was **542,528 KiB**. Both byte comparisons,
six proofs, six refinements and all 15 negative checks passed.

The driver checks the logs for execution of both bodies, all nine
accessors, the forwarder, the callers and recovery lemmas, plus the
applicable safe prototypes. Separate Linux runs at `-verbose 10` found
no inconsistency warning or mention of `MaybeUninit` outside function
ranking data. Client MIR matched versions compiled against the production
declarations and public methods after normalizing private method names.
The unwind checks require three cleanup drops in `exchange` and four in
`use_plain`. Both targets and all selected copies are checked for
refinement within each representation.

An additional rustc check ran separately from the driver. In each
`*_production/slot.rs` generated by `stage()`, inserting `let _ = x.pop();`
immediately before `core::mem::replace` in `exchange` gave E0499 at that
pop, with the original loan still used by the replacement. The command
in each temporary production crate was `rustc +nightly-2026-09-25 --edition 2024 -Awarnings -C panic=unwind --crate-type=lib --diagnostic-width=250 --emit=metadata lib.rs`.

The 15 VeriFast mutations run with unwind enabled. Each must fail with the expected
first diagnostic, source excerpt and function context.

| Change | Failure |
| --- | --- |
| Convert for the whole loan or omit the allocator condition | Missing allocator inclusion at `grant` |
| Omit the loan inclusion or request a static result from push | Missing inclusion in the vector loan |
| Omit `grant` | Missing exclusive reference at the successful return |
| Give the forwarder the incoming lifetime in `exchange` | Missing allocator inclusion for that lifetime |
| Read the vector or end the call lifetime during replacement | Missing header or whole call token |
| Leave the slot open or skip ending the child | Missing closed slot or parent borrow |
| Request `q` during push cleanup or omit recovery on either unwind | Missing closing permission, child fraction or packed vector |
| Supply `'static` from `pass_child` or discard the child borrow | Missing static token or closed vector borrow |

## Lending from an ordinary borrow twice

Run `VF_VEC_JOBS=6 bash repros/lend.sh` in the Vec proof directory
after setup. This [client](repros/lend.rs) starts with one closed borrow
of the ordinary vector and four arbitrary owned elements. It makes two
calls using that same vector. Each call goes through the
[public forwarder](#forwarding-the-reference), replaces through the
returned reference and pops on success, or keeps the rejected input
and unused replacement on failure. Here the client drops each answer.
The [exact value test](round_trip.rs) separately checks the identities
of the values. Both public methods and their prototypes run in each pass.

**Where the allocator permission comes from.** The safe `twice` prototype
gets an `Access<'b, T, A>` containing the mutable reference. Its ownership
is a full borrow of `source` at `'b`. Opening it gives `plain`, which
contains just the typed vector header and `ordinary` from the unguarded
ownership definition. It has no allocator token and no premise about
`'b` fitting in the allocator lifetime. The caller passes exactly those
permissions to `borrow_once` and needs them back before the second call.

The safe `borrow_once` takes `&'b mut Vec<T, A>` directly. Its generated
prototype uses the scoped type interpretation and retains that extra
fraction across `call()`. Its functional contract only requires the
ordinary permissions, thread token and owned inputs. The proof of
`twice` uses this functional contract. It never has to manufacture the
stronger type interpretation for the original borrow.

* `borrow_once` names `func_lft` as `'a`. The block reserves half of its
  token. VeriFast puts `'a` inside the type lifetime of `A`, so the other
  half satisfies the [private prototype](repros/lend.rsspec). The initial
  `Option` moves both owned inputs into that block. The unwrap sees
  `Some`. Rust can drop the remaining `None` on either exit.
* In the prototype proof, `lend` trades a quarter of that call token for
  an allocator fraction. The remaining quarter serves as the parent
  token for `run`. That function lends both permissions for a fresh child.
  Push receives the ordinary vector and allocator evidence together under
  the child borrow. It proves access for the entire lifetime of the
  forwarded reference. The lender ends the child before pop.
* `finish` returns both fractions. If push unwinds, `recover` closes the
  vector before ending the child. If pop unwinds, it restores the shortened
  vector with the same possible element leak as the main proof. The
  `discard` helper puts the answer into a temporary option, takes the
  known `Some` and uses an explicit `mem::drop` call. A ghost flag
  distinguishes its possible unwind, when both fractions are already
  back, from an unwind in `run`. The `lend` proof repays the trade and
  returns the entire borrowed half and ordinary vector on both exits.
  If the first call unwinds, Rust also drops the two unused inputs for
  the second call. The safe prototype recloses the original borrow.

**What remains open.** The [driver](repros/lend.py) asks rustc about
the full incoming lifetime at the same `borrow_once` site. In a separate
production copy, `fn within<'k, B: 'k>() {} within::<'b, A>;` compiles
without changing the MIR of the five callers checked there. Substituting
`'static` gives E0310. In the corresponding VeriFast mutation, asserting
`lifetime_inclusion('b, lft_of_type::<A>())` in `borrow_once` fails.
The ordinary borrow also supplies no allocator token in `twice`.
This technique covers a child loan that ends within the call. It does
not justify an arbitrary reference that outlives that call. The ordinary
push prototype, covariance and full Rust aliasing remain open.

**Composition and checks.** The first pass checks the adapter body and
its implementation of `lend.rsspec`. The second uses that prototype in
the two additional safe callers. Both passes check `run`, `forward`,
`recast`, `discard`, both public target bodies and safe prototypes,
the nine accessors and the conversion and recovery lemmas. The driver
checks selection and return events. The independent verbose logs
showed four return events in each target with abort. With unwind they
showed six in `pop` and eight in `push_within_capacity` in each pass.
These counts include different symbolic paths to the same return.
The unwind checks also required four returns in `lend`, four in
`borrow_once` and six in `twice`.
The driver also checks cleanup drops in the MIR of `run`, `borrow_once`
and `twice`. The pinned header parser sees declarations before the local
Vec definition. The prototype therefore uses a generic pointer, with
`plain` defined in the crate. The only invocation selects `V = Vec<T, A>`.
The raw pointer cast has the same source and destination type at this
call. Its proof preserves the pointer and the order of the arguments.
The proof of the dereference needs the actual typed permissions.

| Mode | Loan implementation | Two calls | Refinement |
| --- | ---: | ---: | ---: |
| Abort | 955 statements in 87.6 s | 980 statements in 47.1 s | 130.6 s |
| Unwind | 960 statements in 50.8 s | 982 statements in 39.8 s | 129.5 s |

The WSL run on 2026-12-21 with `VF_VEC_JOBS=6` took **381.2 s** with
**612,756 KiB** maximum child RSS. It overlapped with the destructor
suite. Statement counts include shared proofs. The driver requires four
return events in `discard` with unwind, including cleanup of the empty
option. Both production snapshots matched byte
for byte. The two passes had identical printed MIR. All seven client
bodies matched the corresponding callers compiled with production
modules. Both refinements checked the targets, nine accessors and the
inlined scalar helper, with the parameter marker fixed across each
comparison. The staging message about the ordinary allocator assumption
refers to a template. None of these proofs uses `-allow_assume`.

There are 19 isolated negative checks with unwind enabled. Eleven test
the implementation and its recovery rules. They remove the allocator
bound, promise a larger token, omit repayment, use the wrong cleanup
branch or amount, omit recovery or the ordinary receiver, swap inputs,
skip either loan recovery or deny unwind in `discard`. Eight test the callers. They remove the
vector or half the promised fraction on each exit, demand an overlong
lifetime or a pre-existing allocator token, or omit closure of the
ordinary borrow. Each must fail at the intended first verifier diagnostic
with the expected source and function or prototype context.

## Tracking the inserted value through one loan

After setup, run `VF_VEC_JOBS=8 bash repros/tracked.sh` from the Vec
proof directory. This check is separate from the main suite. The
[driver](repros/tracked.py) audits the original annotation set,
then replaces the push contract and prototype in temporary copies.
All six generated proof crates pass the assumption audit with no
exceptions. The driver never enables `-allow_assume`.

### What push gives the client

In the main [exact caller](round_trip.rs), the client packages the
new slot into a loan after receiving the functional result. Here
`push_within_capacity` itself packages it. The [rules](repros/tracked.rs)
connect one postcondition to both the public reference and the exact
value clients. The precondition and normal and unwind contracts
matched across all three staged crates in both panic modes.

1. The lender chooses a lifetime and creates a ghost cell containing
   `none`. The `snapshot` predicate owns the header, allocation, initialized
   array, element owners, spare array and half of this record. The
   predicate fixes the original buffer, allocator, pointer, capacity and
   prefix. With `none` it requires the original header and all the original
   spare slots. With `some(y)` it requires one extra initialized element
   `y` and exactly the old spare tail. In the local clients the lender
   keeps the end token. For the public prototype the existing receiver
   borrow supplies the restoration obligation.
2. `start` opens the borrow and combines the halves. Push receives the
   physical resources with `active`, which holds the right to close the
   borrow and the complete ghost record. A full vector takes `cancel`,
   which checks the unchanged state and returns the token fraction.
   The rejected input remains owned by the caller. A modeled push unwind
   returns the split header and `active`. The enclosing safety proof
   restores the header and cancels the loan.
3. After the write and increment, `issue` closes a borrow of `tracked`.
   This predicate has the initialized slot, the unique element owner
   and half the record. The caller gets the other half, identifying the
   inserted value, plus the token fraction and the address `p + n`.
   The header, prefix and remaining spare array go into a checked
   `restore_full_borrow_` proof. It must rebuild `snapshot` for an
   arbitrary later slot value. The [singleton join](repros/backing.rs)
   preserves logical order even when all zero-sized addresses coincide.
4. For the public signature, `forget_value` converts the tracked borrow
   to a full borrow of the element at its storage lifetime. The inverse
   uses both halves to record the value present at return. Only ghost
   bookkeeping is discarded. The checked `grant` rule uses the same
   [conditional support](#conditional-storage-support) as the earlier
   prototype, with the two borrows already split. The public result
   contains the ordinary `&'a mut T` permission.

The exact clients instead open the tracked slot. Their access uses
the function lifetime, the allocator's type lifetime and the inclusion
in the storage lifetime proved by push. Each exchange checks the old
value, writes the new one and closes the slot with the updated record.
The second caller reopens the **same** loan. Neither caller can read the
header yet. Both end the local lifetime, use the matching end token and
recover the full array and its owners before calling pop. The second caller uses a nested `Returned` pair to
keep all three values available to its caller, including for types
with destructors.

| Inputs and branch | Returned owners | Spare storage after the call |
| --- | --- | --- |
| `a, b` with space | `a`, `Some(b)` | `some(b)` followed by the old spare tail |
| `a, b, c` with space | `(a, b)`, `Some(c)` | `some(c)` followed by the old spare tail |
| Either caller at capacity | Same values returned directly | Unchanged |

The spare entry records the bits left by the read. It conveys no second
owner. On a pop unwind the initialized prefix still ends in the final
replacement. The existing `retire_last` proof restores the shorter vector
and permits leaking that last element on the modeled edge. The unwind
MIR contains cleanup drops for two locals in the first caller and four
in the second. The driver checks their identities. The pinned
`mem::replace` specification rules out unwind from the exchanges.

### Dropping the displaced input while the loan is live

The [third safe client](repros/slot_drop.rs) exchanges `a` for `b`,
calls `mem::drop` on `a`, exchanges `b` for `c` through the same reference
and then pops. The first exchange and the record update finish before
the drop. The client closes the slot borrow but keeps its handle and
token. The header, old prefix and remaining spare array are still
inaccessible. A Boolean ghost value identifies the unwind from this
call. The Rust temporary `displaced` contains `Some(a)` while the loan
is closed. Taking the value leaves an empty option on both exits from
`mem::drop`. The pinned `take` and `unwrap` specifications apply to a
known `Some`. This arrangement also avoids an unreachable cleanup block
for a moved local in the pinned translation. Dead-code checking stays on.

| Exit | Checked state |
| --- | --- |
| Full vector | The old vector is unchanged. The caller gets `Some(a)`, `b` and `Some(c)`. No input was dropped. |
| Push unwinds | The existing header recovery restores the unchanged vector. |
| Dropping `a` unwinds | The proof ends the loan and recovers length `n + 1`, the old prefix followed by `b`, all corresponding owners and the original spare tail. Rust drops the pending `c` during cleanup. No pop occurred. |
| Pop unwinds | The existing shorter-vector proof applies to the final replacement `c`. The displaced `b` goes to cleanup. |
| Normal return after insertion | The original length, buffer, prefix and owners are restored. The spare head records `c`. The returned fields are `None`, `b` and `Some(c)`. |

The unwind contract for the middle call retains the slot borrow, the
matching death and recovery obligations and the half-record for `b`.
The safety proof uses these to recover the exact array and spare tail
before closing receiver ownership. The driver requires two return
events with abort and fifteen with unwind. It checks that MIR places the
explicit drop between the two exchanges and contains its cleanup block.
The `drop_unwind` control denies this particular unwind and must fail
in the body. See [destructor unwind coverage](#destructor-unwind-coverage)
for the reason to use an explicit call.

### Arbitrary exchanges in the public caller

The [fourth client](repros/slot_many.rs) calls `push_within_capacity`
once with `a`. On success it exchanges the value in the returned slot
with a local initially holding `b`. The public version uses safe Rust
throughout. Each iteration opens and closes the tracked borrow of the
same `&mut T`. The header and the rest of the array stay hidden.
The separate
[handle proof](#repeated-replacement-through-one-slot) covers calls
through a borrowed slot wrapper.

The invariant relates the two owners to the parity of `count - left`.
The loan protects the element identified by the two halves of the ghost
record. The other value is owned by `pending`. Each step takes that owner,
exchanges it for the slot value, updates the record and returns the
borrow token. The decrement requires `left > 0`. There is no unrolling
or bound below `usize::MAX`. These results hold for arbitrary `T` and
use no Rust comparison between values.

| Entry and exchanges | First field if kept | Second field | First spare slot |
| --- | --- | --- | --- |
| Full | `Some(a)` | `Some(b)` | No spare slot |
| Room, zero or positive even count | `Some(b)` | `Some(a)` | Bits of `a` |
| Room, odd count | `Some(a)` | `Some(b)` | Bits of `b` |

A full vector ignores `discard`. With room and `discard == true`,
the client explicitly drops the outside value before pop and returns
`None` in the first field. If that drop unwinds, the proof ends the
loan and restores the original prefix followed by `a` for an even
count or `b` for an odd count, with its owner and the old spare tail.
No pop has run. After normal pop the spare entry conveys no owner.

The MIR checks require a loop back to the counter test, the exchange
through `slot`, the decrement and a separate explicit drop before pop.
`pending.take()` leaves `None` for the implicit drop at reassignment.
On explicit drop unwind, cleanup also sees `None`. If pop unwinds
after the caller chose to keep the outside value, cleanup drops that
owner. The [implicit destructor limitation](#destructor-unwind-coverage)
still applies. This proof uses the same pinned option, arithmetic and
memory contracts as the handle proof.

### Scope and measurements

| Configuration | Abort, statements and time | Unwind, statements and time | Refinement, abort and unwind |
| --- | ---: | ---: | ---: |
| Public methods with conditional support | 1,201 in 23.7 s | 1,304 in 23.5 s | 47.7 s and 47.9 s |
| Ordinary receiver and private push | 1,153 in 24.2 s | 1,253 in 24.8 s | 46.3 s and 47.5 s |
| Covariant declarations and borrowed view | 962 in 23.4 s | 1,047 in 23.3 s | 46.7 s and 47.4 s |

The four-client run from the Windows checkout under WSL took
**308.8 s** with eight workers and **542,360 KiB** maximum child RSS.
The [obligation diagnostics](#pinned-release-probes) ran concurrently
for part of this time. The statement counts overlap.

The public and independent checks fix the parameters of RawVec during
the borrow. Only the public configuration checks the generated safe
push prototype. Its receiver needs extra support for expiring storage
containing bytes. The independent proof uses ordinary receiver ownership
and a private push with explicit preconditions. Pop and all nine accessors
keep their safe signatures and prototype checks. The view proof
keeps the production type declarations and checks the private bodies
through an ordinary transparent view. All four clients have checked
safe prototypes in all three configurations. Local access does not establish
the missing outlives relation for an arbitrary escaping reference.

Each verbose log must show the target and accessor bodies, the loan and
recovery lemmas and all four caller bodies. The checks require 4 and 8
executed return statements for push in abort and unwind, 4 and 6 for
pop, 2 and 6 for the one-write client and 2 and 10 for the two-write
client. The explicit drop client has 2 and 15 events, and the loop
client has 5 and 19. Several symbolic executions can cover the same
Rust branch.
The same [trusted dependencies](#trusted-dependencies) apply, including
the scalar contract checked before the unwind passes and the limits on
mutable reference translation.

Both production snapshots matched byte for byte. Staging from the
Linux and Windows checkouts produced identical Rust inputs for all
six proofs. The six refinements covered the public targets, accessors and every selected private copy
against its corresponding unannotated crate. The MIR comparisons
checked all four callers against public calls on the original types and
compared the private targets with the corresponding public bodies.
Only the private method names are normalized. In each mode rustc
rejected an early `x.pop()` in both the direct and view versions of the
two-write and loop callers. The driver requires E0499 identifying
the original push, conflicting pop and later use of the slot for each.

Of 55 VeriFast controls in isolated unwind crates, 51 change ghost
code only. The last four change only executable Rust in the public loop
client and must compile before verification. The runner checks the first
error, source fragment and enclosing body or prototype. In particular,
`ordinary_escape` tries to deduce storage coverage for the whole
incoming lifetime in the ordinary client.
The client can perform the second exchange but cannot prove this claim.
This test refers to the actual storage lifetime. An allocation known to cover
the entire receiver lifetime would suffice.

| Controls | Obligations tested |
| --- | --- |
| `header`, `prefix`, `element`, `slot` | No residual header, prefix, element owner or points-to chunk after issuing the loan |
| `full`, `no_issue`, `wrong_slot`, `push_tag` | Token return on both branches, exact address and initial record |
| `append`, `unchanged`, `stale` | Restoring the array, allowing a changed value and updating the record for an arbitrary caller |
| `lifetime`, `no_forget`, `no_grant`, `lost_unwind` | Storage inclusion, both reference conversions and cancellation on unwind |
| `first`, `wrong`, `middle`, `last`, `duplicate` | Both exchanges, exact displaced and popped values and unique ownership |
| `alias`, `before_end`, `early`, `ordinary_alias`, `ordinary_escape` | Header exclusion, death token and the limit of access from an ordinary borrow |
| `zero_capacity`, `max_zst`, `storage` | No implicit exclusion of zero capacity, maximum ZST length or nonstatic storage |
| `spare`, `unwind`, `no_cancel`, `no_retire` | Final spare contents, exact unwind prefix and both cleanup paths |
| `drop_unwind`, `drop_flag`, `drop_dead` | Destructor unwind, cleanup branch and lifetime termination |
| `drop_record`, `drop_size`, `drop_spare`, `drop_reuse` | Precise length, last value and spare tail on destructor panic, with no second owner |
| `drop_alias`, `drop_owner`, `drop_wrong` | Inaccessible header, consumed input and value seen by the next exchange |
| `loop_alias`, `loop_stale`, `loop_initial`, `loop_close` | The header stays inaccessible. A step must advance the record, read the current value and return the loan token. |
| `loop_zero`, `loop_max`, `loop_parity` | Neither count endpoint can be excluded and the slot can change. |
| `loop_owner`, `loop_unwind` | Dropping the outside value consumes its owner. Recovery must select the correct last element. |
| `loop_early`, `loop_step` | An early exit violates the record on drop unwind. Subtracting two can underflow. |
| `loop_discard`, `loop_result` | Reversing the discard branch or swapping the output fields violates the exact result. |

## Conditional storage support

Run `VF_VEC_JOBS=8 bash repros/backing.sh` in the Vec proof directory
after setup. This check uses the ordinary functional contracts of both
targets. It changes how the public prototype obtains permission for
the returned reference. The [driver](repros/backing.py) checks erasure
of the Vec annotations and runs without `-allow_assume`. The separate
ordinary assumption printed during setup is absent from these inputs.

### What the receiver supplies

The [backing predicate](repros/backing.rs) is attached to the allocation
lifetime and capacity in `Vec.own`. Its conditions are independent of
the current length. A pop can create a spare slot in a full vector.

* `plain_owner` takes the original header, initialized prefix, element
  ownership and spare storage. It proves the new ownership directly
  if capacity is zero, `T` has size zero or the allocation lifetime
  covers `'static`. Empty length alone is insufficient. The generic
  allocator specification leaves the backing of `Global` abstract.
* Otherwise the lender supplies `[f]lifetime_token(r)` for any lifetime
  `r` included in the allocation lifetime, with `0 < f <= 1`.
  `scoped_owner` proves that the previous allocator token suffices by
  choosing `r = lft_of_type::<A>()`. It returns the token untouched
  in each of the three cases above.
* On success the public proof keeps the vector header, prefix and tail
  in the restoration context. It lends the slot and the evidence
  together. The checked inverse accepts an arbitrary later value with
  ownership and restores the evidence at the same duration and fraction.
  `activate_slot` splits the joint borrow. For bytes on expiring storage
  it derives inclusion of the requested lifetime `k` in `r` from the
  fractional borrow of the token. Transitivity then gives inclusion
  in the allocation lifetime. The other paths use `lend_zst` and
  `static_outlives`. The result is a full exclusive borrow for `k`.
  Asking additionally for inclusion in the allocator type lifetime on
  the expiring path fails in `lend_slot`.

This proof reduces the additional requirement to allocations with
positive capacity, nonzero-sized elements and no static guarantee.
Deriving that resource from an arbitrary pre-existing mutable borrow
remains open.

### Calling with ordinary storage

The [client](repros/supported.rs) takes the transparent mutable view.
Its ownership is just a full borrow of ordinary contents. On `Err`,
`use_ordinary` returns the input and unused replacement. On `Ok` it
chooses the intersection of the incoming borrow and a fresh lifetime
for `k`. It uses `func_lft` as `r`. The pinned function entry rule and
the allocator invariant establish that this duration is covered by the
allocation. The client sets aside half its call token only in the case
that needs it. The joint loan also protects the vector header and
all other elements. The client uses the same `activate_slot` lemma as
the public proof, replaces the element and closes the slot.

Ending the child restores the header, prefix, slot, tail and any
temporary fraction. The client checks that it has the entire call token
again before pop. On push unwind it has not started the child. On pop
unwind the child has ended. The earlier qualification about a possible
leak of the removed element on modeled pop unwind still applies.
This client uses the methods' functional contracts. Its local lifetime
argument cannot supply evidence for an arbitrary escaping reference.

`use_exact` runs the same Rust body with the [main value proof](round_trip.rs)
adapted to the same ordinary view. It proves the original input comes
back from replacement and the replacement comes back from pop, with
unchanged prefix, buffer, length and capacity. On failure it proves
both values return unchanged. The two specifications are checked
separately. The driver requires identical printed client MIR against
the production declarations in both modes, allowing for the checked
private method names and the two client names. It checks cleanup drops
of the unused replacement and the displaced value.

### Zero-sized elements and array order

When `T` is zero-sized, `p + n == p`. In a separate branch with that
equality explicit, directly joining the initialized arrays could select
the new singleton first. The resulting list was `append([item], xs)`.
The checked `append_slot` lemma temporarily closes the prefix in its
own predicate, builds the singleton, then opens the prefix before the
join. It proves `append(xs, [item])` with the zero-size case explicit.
The supplemental public inverse and both clients use this lemma.
The ordinary main run retains its previously checked annotations.

### Results and controls

| Run | Checked methods and callers | Abort | Unwind |
| --- | --- | ---: | ---: |
| `backed` | Fixed parameters, both public bodies and safe prototypes, both ownership conversions, ordinary and exact view clients, main safe round trip | 1,063 | 1,116 |
| `view` | Original covariant declarations, private copies of both targets and the nine accessors, ordinary and exact view clients with safe prototypes | 703 | 724 |

Counts are overlapping verified statements. The view proof removes the
Vec type interpretation. It uses the same `activate_slot` lemma as
the public proof for the slot and temporary fraction. Both checks use
the same pinned permissions, ghost cells, Rust primitives and scalar
import as the main suite. They add no external caller specification.
By-value covariance and full Rust aliasing semantics remain open.

The Windows checkout run under WSL took **212.1 seconds** with eight
workers. Maximum child RSS was **610,996 KiB**. Both byte comparisons,
four proofs, four refinements and 25 negative checks passed. Separate
Linux runs at `-verbose 10` confirmed selection of both targets, clients
and the slot lemmas. They produced no inconsistency warning or mention
of `MaybeUninit` outside function ranking data.

The driver runs 20 mutations and five boundary checks with unwind
enabled. Each must match the first diagnostic, source text and
function. These checks run separately from the main suite.

| Mutations | Failure |
| --- | --- |
| Remove the zero-capacity, zero-size or static exception | Ordinary ownership cannot supply the extra coverage or token |
| Omit the token, its coverage, fractional inclusion or transitivity | The support proof loses a token or a required lifetime inclusion |
| Omit the zero-size conversion | Missing ordinary exclusive slot borrow |
| Demand the allocator type bound or halve the recorded fraction | Unsupported inclusion or missing support in the inverse |
| Leave the prefix exposed or specify prepending | Wrong order of the singleton and prefix |
| Omit the call lifetime proof or request coverage of the parent | Missing inclusion in the allocation lifetime |
| Inspect the live header, change the fraction or skip activation | Missing header, joint loan or ordinary slot borrow |
| Omit child death or withhold the supporting fraction | Missing death proof or complete call token |
| Skip the ghost record update | The stored item cannot be identified with the replacement |

The five boundary checks insert assertions in `use_ordinary` in the
covariant run. VeriFast must reject each with `Assertion might not hold`.

| Point in the client | Claim rejected |
| --- | --- |
| Full vector, before returning the two inputs | Capacity is positive |
| Same branch | A vector of zero-sized elements has length below `usize::MAX` |
| After obtaining the exclusive reference | The new length for zero-sized elements is below `usize::MAX` |
| After recovering the call token | That same strict upper bound still holds |
| After recovering the call token | Inserting the first element that occupies bytes implies static storage |

These tests guard against accidentally ruling out those cases in
the symbolic proof. They do not establish that a constructor can
produce every modeled state.

A separate rustc test used the `production` tree created by
`repros.backing.stage()`. Inserting `let _ = x.pop();` immediately
before both `core::mem::replace` calls in `supported.rs` produced
E0499 twice in each panic mode. Both errors identified the added pop
as the second borrow and the subsequent replacement as the use of the
first borrow. Run this from the proof directory after setup to repeat
the compiler check in a temporary directory.

```bash
. ./toolchain.sh
python3 -B - <<'CHECK'
import os, re, tempfile
from pathlib import Path
from repros import backing as b

with tempfile.TemporaryDirectory() as work:
    os.chdir(work)
    b.stage()
    path = Path("production", b.CLIENT)
    code = path.read_text()
    use = "let original = core::mem::replace(slot, replacement);"
    overlap = "let _ = x.pop();"
    b.c.require(code.count(use) == 2, "Review the two callers")
    path.write_text(code.replace(use, overlap + "\n            " + use))
    for args in (b.c.ARGS, b.c.UNWIND_ARGS):
        cmd = ["rustc", "+nightly-2026-09-25", *args.split(), "--crate-type=lib",
               "--diagnostic-width=250", "--emit=metadata", "lib.rs"]
        out = b.c.run(args, cmd, cwd="production", negative=True)
        b.c.require(re.findall(r"^error\[(E\d+)\]", out, re.M) == ["E0499"] * 2, out)
        b.c.require(out.count(overlap) == out.count(use) == 2, out)
    os.chdir(b.c.HERE)
CHECK
```

## Storage lifetime

The last step for a nonzero-sized slot is the pinned rule
`full_borrow_at_lft_to_full_borrow(k, aid.lft, t, slot)`. Its lifetime
premise is `lifetime_inclusion(k, aid.lft)`. The [public proof](verified/vec/mod.rs)
now gives `lend_slot` just that premise. The slot permission, value
ownership, protected remainder and inverse of the loan are unchanged.

When `lifetime_inclusion('static, aid.lft)` holds, `static_outlives`
establishes the relation from the receiver to `'static`. Transitivity
then proves the exact premise above. This path uses no Rust type bound.
The independent [allocator probe](repros/regions.rs) rules out treating
this as an automatic result for `Global` with the pinned specifications.

The [borrowed view](loans.rs) on the original types carries a ghost
witness `r`. For nonzero-sized elements the view proves that its loan
fits in `r`. The protected contents show that `r` fits in the allocation.
This separates the two obligations so the borrow can shorten without
changing the lender's guarantee. Sending the view, closing either target
on unwind, restoring a changed slot, and unnesting a borrow of the view
all preserve the witness. The functional push contracts require coverage
of the result lifetime only when there is room for a nonzero-sized slot.
The view itself keeps the evidence across calls, including a pop that
could make room.

`allocator_contents` proves that the original vector resources imply the
protected contents with `r = lft_of_type::<A>()`. The abort client
[`storage_loan`](loan_clients.rs) instead chooses `r = id.lft`. Its unsafe
contract accepts an opened vector, ownership of the input, the thread
and receiver tokens and coverage by the storage for nonzero-sized elements.
It returns the end token on both exits. Success delivers an ordinary
element borrow for the receiver lifetime. Failure delivers the original
owned input. The caller supplies the storage fact explicitly, so this
client does not prove that the ordinary safe Rust receiver implies it.

| Mutation | Observed failure |
| --- | --- |
| `static_without_loan` | Omitting `frac_borrow_lft_incl` loses the postcondition of `static_outlives`. |
| `static_extra_bound` | Immediately after constructing a nonzero-sized public reference with static storage, VeriFast cannot establish that the allocator type outlives the receiver. |
| `storage_view_bound` | The nonzero-sized success path of `Loan::push` also cannot establish that type bound. |
| `storage_view_restore` | Restoring the allocation lifetime in place of the chosen witness leaves the continuation without the required `contents` permission. |
| `short_storage` | Removing the coverage premise from `storage_loan` prevents the call to `use_loan`. |

## Zero-sized slot loans

The driver checks the position of the sole imported bound in the public
push prototype. The entire storage argument before `lend_slot` is guarded
by `if std::mem::size_of::<T>() != 0`. Only the branch without static
backing imports the bound. The ordinary ownership formula, caller-visible
functional contracts and Rust code are unchanged.

For an initialized cell, [`move_zst_cell`](verified/vec/mod.rs) converts a
single typed points-to permission at the allocation lifetime to a byte array.
At size zero this array opens to pointer limits and the empty byte list.
The proof also obtains the alignment and `of_u8s_::<T>(nil) == some(v)`
from the **source permission**. Closing an empty byte array at the receiver
lifetime and converting it back preserves the exact value and address.
There is no general claim about the decoder of an uninhabited type or
about another type with the same layout.

`lend_zst` proves both directions under `full_borrow_implies`. Each
direction carries the current element ownership separately. In particular
the inverse uses the value at the end of the loan. The lifetime of the
full borrow stays `k`. Only the storage lifetime of the enclosed cell
changes. `full_borrow_at_lft_to_full_borrow(k, k, t, p)` can then use
reflexivity. The header, prefix and tail stay in the original restoration
proof. A coincident address does not grant ownership of another element.

The same lemmas run in the [covariant view](loans.rs). `from_borrow` and
`use_loan` need no lifetime inclusion for a zero-sized element. The
witness still identifies the borrow to restore. `Loan::push` and `Loan::push_borrowed`
both return standard mutable references. Neither the view proof nor its
clients enable `-allow_assume`. The ordinary public runs still enable
that flag for nonzero-sized slots without static backing. All six main
runs require both lemma bodies. The driver extracts them together with
`static_outlives` into an independent `#![no_std]` crate. That check
passed with 65 statements, unwind enabled,
no function filtering, no external contract file and no assumption flag.

| Mutation | Observed failure |
| --- | --- |
| `zst_nonempty` | Removing the size premise loses the equality between the empty decoding and the source value. |
| `zst_lost_own` | Removing the element ownership prevents closing the destination borrow contents. |
| `zst_wrong_inverse` | Restoring to `k` instead of the backing lifetime leaves the original typed permission missing. |
| `zst_outlives` | The converted borrow does not prove `lifetime_inclusion(k, backing)`. |
| `zst_last_slot` | After creating the public reference, VeriFast cannot establish `len + 1 < usize::MAX`. |
| `zst_extra_bound` | At the same return, it cannot establish that the allocator type outlives the receiver. |
| `zst_view_bound` | A successful `Loan::push` on the covariant declarations does not imply the allocator type bound. |
| `zst_view_convert` | Skipping the reindexing in `Loan::push` fails to prove inclusion in the allocation lifetime. |

The first four failures are in the isolated lemmas. The next two are in
the public prototype and the last two are in the covariant loan method.
All eight run with unwind enabled.

## Zero-sized types and the RawVec warning

The existing RawVec run reports a Redux inconsistency even though its exit
code is zero. With `-verbose 1` the warning follows the call to
`array_at_lft__to_array_at_lft_MaybeUninit` in
[`RawVec::into_box`](../../raw_vec/mod.rs/verified/raw_vec.rs#L1311).
At `-verbose 10` the trace shows two incompatible rules when `T` has size zero.

* The [standard specification](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L474-L480)
  equates the sizes of `MaybeUninit<T>` and `T`.
* The [generated size axiom](https://github.com/verifast/verifast/blob/26.10/src/verifast1.ml#L6519)
  gives the [abstract struct](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L429)
  `MaybeUninit<T>` a strictly positive size.

Run these diagnostics from this directory after setup.

```bash
vf="$HOME/.verifast/toolchains/verifast-26.10/bin/verifast"
"$vf" -verbose 10 -rustc_args '--edition 2024' repros/maybe_size.rs
bash repros/zst.sh
```

The [small probe](repros/maybe_size.rs) triggers both rules and reports
the warning and `0 errors found`. Its result cannot certify the size
property. It is never imported. Neither target uses this conversion.
The Vec proofs use `array_at_lft_` for spare storage and reject any
inconsistency diagnostic in a positive run. I also repeated the six
positive Vec commands above with `-verbose 10`. All six selected both
targets and produced the same statement counts. None logged a Redux
axiom trigger for `MaybeUninit`. The only trace lines mentioning it concerned
function ranks. This observation is specific to these runs. The pinned rules still conflict and need review before verifying
methods that expose `MaybeUninit<T>`.

The [separate boundary checks](repros/zst.sh) first require the unchanged
covariant abort run to succeed. They then add one ghost assertion immediately
before each return, keeping the Rust code unchanged. The assertions are
conditional on `size_of::<T>() == 0`. All four failed at the specified
assertion in the expected target body.

| Return | False claim about the original length `n` when `T` has size zero |
| --- | --- |
| `pop` returns `None` | `n > 0` |
| `pop` returns `Some(last)` | `n < usize::MAX` |
| Push returns `Ok` | `n + 1 < usize::MAX` |
| Push returns `Err` | `n < usize::MAX` |

The unchanged check took 25.7 s and each rejection took 26.1–27.9 s.
These four additional tests are separate from the 55 main mutations. They
check that the verifier cannot discard the boundaries in these proofs.
They cannot establish overall logical consistency or reachability from
every constructor.

### Positive size rule for Rust structs

Run `bash repros/struct_size.sh` separately after setup. This minimized
[diagnostic](repros/struct_size.rs) is excluded from all positive crates.
It took 2.1 s on the shared checkout. The command succeeds when it
reproduces the discrepancy in both panic modes.

* Rustc's test instantiates a transparent wrapper with a zero-sized
  payload that implements `Drop` and has alignment 64. Its size is zero,
  its alignment is 64 and `needs_drop` is true. This instance serves
  only as a counterexample to the universal size claim.
* VeriFast 26.10 accepted `size_of::<Wrapped<T>>() > 0` unconditionally.
  The verbose trace reports `Redux: Axiom Wrapped_size_limits triggered`.
  The [struct size rule](https://github.com/verifast/verifast/blob/26.10/src/verifast1.ml#L6519)
  asserts a strict lower bound even for a transparent Rust struct. Unlike
  the `MaybeUninit` conflict above this example needs no second size rule
  and produces no inconsistency warning.
* With identical Rust source and only the claim changed, VeriFast
  rejected `size_of::<T>() > 0` for a bare type parameter. The Vec
  verification keeps the element types generic. The earlier boundary
  tests and the [owned conversion tests](#zero-sized-prefix-conversion)
  independently check that these proofs cannot discard the zero-sized
  cases at the selected program points.

An attempted by-value lifetime coercion used a transparent wrapper with
a lifetime marker. Both size-conditional decoding claims still passed
when the observations on which they should have depended were removed.
The wrapper could never have size zero under this rule. That proof was
discarded. The remaining zero-sized results concern the abstract element
type and the stated model. Instantiating them with arbitrary named Rust
structs still depends on sound treatment of those layouts.

## Further targets under abort

The fixed-parameter abort run also checks seven further targets. Their
contracts and proofs are adapted from the release's
[Vec example](https://github.com/verifast/verifast/tree/26.10/tests/rust/safe_abstraction/vec/verified).
The [guide](README.md#further-targets-under-abort) lists the functions.
The driver names each body in `PORTED`. The abort run must report body
execution for each, and the prototype check for each safe method. No
other configuration may verify them. The refinement from the fixed
production crate to the proof crate must cover each of them.

| Method | Adaptation |
| --- | --- |
| `from_raw_parts`, `from_parts` | Release contracts. Call the local Global axiom. |
| `from_raw_parts_in`, `from_parts_in`, `set_len` | Release contracts. The UB check macro is expanded by hand as in the release. |
| `RawVec` and `RawVecInner` constructors, `new_cap` | Release contracts. |
| `truncate` | Release contract. Reopening Vec, RawVec and RawVecInner relates `as_mut_ptr` to the base. `Vec_inv2` bounds the subtraction. |
| `swap_remove` | Release contract and safety proof. Local readonly references replace the release's shared Vec borrow. The out-of-bounds path keeps the release's cut, now audited. |
| `try_remove` | New. One overlapping `ptr::copy` shifts the tail. `vals__of_u8s__take` recovers the original values. No trusted step. |
| `remove` | New. Delegates to `try_remove` and cuts the `None` path. |

Two trusted steps appear only here. `produce_Allocator_Global` restates
the pinned std lemma for the crate's own `Global`. The driver requires
exactly one lemma and one `assume(false)` in its delimited block.
`swap_remove` and `remove` call a nested `fn assert_failed(..) -> !`.
VeriFast 26.10 drops specless functions under `-skip_specless_fns`, and
an annotation inside a function body becomes a ghost command. The nested
helper therefore cannot be called. Each method has one `assume(false)`
directly before that call. The driver requires exactly these two sites.
The helper is safe code returning `!`. With `panic=abort`, nothing
returns to the caller.

Each mutant changes one executable fragment of a further target. All
fourteen were rejected at the intended obligation in the named method.

| Method | Mutation | Observed distinguishing evidence |
| --- | --- | --- |
| `from_parts_in` | Store `capacity` as the length | Cannot prove the stored length equals `length` |
| `from_raw_parts_in` | Pass `length` as the capacity | Cannot prove `capacity <= capacity_` |
| `set_len` | Delete the store | Cannot close `Vec` with `new_len` |
| `truncate` | `>` for `>=` | Missing `array_at_lft` for the suffix at `ptr + len` |
| `truncate` | Drop from offset 0 | Missing `array_at_lft` at the slice pointer |
| `truncate` | Delete the length store | Cannot close `Vec` with `len` |
| `swap_remove` | `>` for `>=` | Missing `points_to_at_lft` at `ptr + index` |
| `swap_remove` | Copy two elements | Missing destination bytes for two elements |
| `swap_remove` | Keep the length | Missing `Vec` with `length - 1` |
| `try_remove` | `>` for `>=` | Missing `array_at_lft` at `base + index` |
| `try_remove` | Copy one more element | Missing source bytes for `len - index` elements |
| `try_remove` | Swap source and destination | Cannot prove the destination offset |
| `try_remove` | Keep the length | Missing `Vec` with `length - 1` |
| `remove` | Remove index 0 | Missing `array_at_lft` at `base + 0` |

On 2026-12-22 in Paris the full suite passed on top of
`7874679afc6`, with `swap_remove`, `try_remove` and `remove` in the
working tree. It took **570.4 s** under WSL with `VF_VEC_JOBS=8` and a
maximum child RSS of **550,080 KiB**. The abort proof crate verified
1,328 statements. The earlier commit with the other further targets
passed the same suite in 554.3 s.

Unwind checking of these methods is future work. Each body would also
have to restore the split header that `as_ptr` and `as_mut_ptr` leave
on their modeled unwind path. The [guide](README.md#further-targets-under-abort)
lists the blockers for the remaining targets.

## Trusted dependencies

1. **Compiler and verification stack.** rustc, its type and borrow checks, MIR,
   the pinned MIR exporter and translator, VeriFast symbolic execution and Redux,
   the refinement checker, and the staging/selection checks are trusted. These
   tools are not foundationally verified. Rust compiler warnings are suppressed
   for the staged alloc context. Memory and arithmetic proof checks remain active.
   `-skip_specless_fns` deliberately excludes the surrounding crate. Type definitions,
   attributes and compile-time constants come from the stated build, including the
   release's [support crate](https://github.com/verifast/verifast/tree/26.10/tests/rust/safe_abstraction/vec/original).
   This is verification of the selected modules in that context.
   The [pinned translator](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_translator/vf_mir_translator.ml#L5661-L5698)
   constructs internal fieldwise upcast lemmas with a synthetic
   `#assume(false)` body. The Vec proofs do not call those generated lemmas.
   The explicit `RawVecInner_own_mono` uses the ordinary prelude
   `own_mono` rule for the allocator. The no-assumptions check covers
   user annotations. It does not certify the translator itself.
2. **Rust values and memory.** The pinned [Rust prelude](https://github.com/verifast/verifast/tree/26.10/bin/rust)
   provides typed points-to chunks, layout/size/alignment laws, pointer limits,
   provenance arithmetic, machine integer bounds, integer multiplication/division
   lemmas, lists, `nth`, `take`, `drop`, `append` and `foreach` splitting and
   composition. The translator lowers pointer addition and typed `ptr::read` and
   `ptr::write` to primitive operations. These are the semantic basis for the
   proof of valid initialized reads and exclusive writes. There is no local
   axiom for a Vec operation.
3. **Ownership and loans.** `rust_belt/general.rsspec`, `lifetime_logic.rsspec`,
   `points_to_at_lifetime.rsspec`, auxiliary lemmas and the aliasing specifications
   provide type interpretations, ownership, Send, full and fractional borrows,
   restore continuations, masks, reference initialization, lifetime tokens,
   borrow conversion, typed arrays, byte conversion, splitting and joining.
   The zero-sized proof specifically uses `to_u8s__at_lft`,
   `from_u8s__at_lft` and the empty case of `array_at_lft_` from
   [the pinned storage rules](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/points_to_at_lifetime.rsspec).
   The transfer under the loan uses `full_borrow_implies` with two checked
   directions and the prelude's `full_borrow_at_lft_to_full_borrow`.
   The `init_header_ref` lemma checks the continuation that returns the original
   permission, but relies on `open_frac_borrow_for_init_ref_lemma` and
   `close_frac_borrow_for_init_ref_lemma`. The [pinned declarations](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/lifetime_logic.rsspec#L483-L496)
   explicitly flag these extensions beyond RustBelt for soundness review.
   The proof takes valid Rust `T` ownership and an allocator satisfying its
   interpretation as inputs. This accounts for non-Copy and Drop values on
   normal returns. The cleanup path uses the generic `drop_in_place` contract.
   The [destructor client](#single-crate-destructor-client) separately verifies
   its own `Drop` body and generated prototype. It relies on the compiler
   for dispatch and on the pinned contracts of `drop_in_place` and
   `mem::drop` for ownership consumption. Only the explicit call is
   used to justify a destructor unwind to the caller. See the
   [translation diagnostic](#destructor-unwind-coverage). The implementations of
   destructors for Vec, the allocator and the elements are outside the proof.
   The borrowed view also uses `with_type_interp` and
   `ghost_rec_perm_top_weaken` for the two directions of `full_borrow_implies`
   in its Send proof. It uses `full_borrow_mono` for lifetime shortening.
   The nested borrow uses [`full_borrow_unnest`](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/lifetime_logic.rsspec#L178-L184)
   for the intersection and `lifetime_inclusion_glb` for the inclusion
   of the shorter lifetime in that intersection. The checked inverse
   reconstructs the pointer field and the original inner borrow together.
   The clients rely on `lifetime_intersection`, the token and inclusion
   lemmas, `borrow`, `end_lifetime` and `borrow_end`. The direct caller
   also uses `reborrow`, `end_reborrow`, `open_full_borrow` and
   `close_full_borrow` with the generated Vec full-borrow contents.
   The proof checks both directions of the conversion between a full
   borrow of the vector and the loan of the slot with the remaining resources.
   In the safe callers, `leak full_borrow(...)` discards a handle to a
   closed loan. The corresponding end token remains available to the
   lender. The proof uses that token to recover the protected resources
   after the loan dies. This is separate from the permitted loss of the
   last element on the hypothetical pop unwind path.
   The caller borrows the exact fraction produced by `lifetime_token_trade`
   and uses [`full_borrow_into_frac`](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/lifetime_logic.rsspec#L259-L265)
   and [`frac_borrow_lft_incl`](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/lifetime_logic.rsspec#L305-L308).
   `recover_allocator` requires the end token, proof of death of the
   matching lifetime and the original trade receipt. It returns the same
   half of the caller's function token. The scoped receiver proof also
   uses `full_borrow_split`. The static proof starts with the persistent
   token from `produce_lifetime_token_static` and uses the same fractional
   borrow rule. It discards only the end token for the persistent fraction.
   The view's ghost witness uses the standard `exists` predicate. These
   steps require no new prelude rule.
   The exact value proof uses the pinned [ghost cells](https://github.com/verifast/verifast/blob/26.10/bin/rust/ghost_cells.rsspec#L3-L19).
   `create_ghost_cell` makes a logical record. Its fractional permissions
   agree on the value, and `ghost_cell_mutate` requires the entire permission.
   After the loan ends, `ghost_cell_leak` discards access to the record.
   Storage and `T` ownership remain separate throughout. The checked
   `tracked_slot` predicate couples the record to the actual slot contents.
   In the [separate tracked proof](#tracking-the-inserted-value-through-one-loan),
   `issue` uses these same ghost cells with `option<T>` and the existing
   strong borrow rules. `forget_value` proves the conversion to a slot
   borrow at the allocation lifetime. The checked `grant` rule completes
   the conversion to `<T>.full_borrow_content`. No new trusted rule is needed.
4. **Standard primitive specifications.** [std/lib.rsspec](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec)
   supplies `Allocator`, its lifetime and Send laws, `alloc_block_in`, repeated
   `Layout`, niche `UsizeNoHighBit`, `NonNull` metadata, non-null, cast and address
   operations, `size_of`, `align_of`, `MAX_SLICE_LEN`, `Option` and `Result`
   interpretations, and [`mem::replace`](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L424-L427)
   for the clients. The latter exchanges the typed value at the destination
   with the argument and cannot unwind. For the direct clients,
   [`Option::take`](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L1553-L1556)
   returns the old option and writes `None` without unwinding.
   [`Option::unwrap`](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L1573-L1576)
   may unwind only for `None`. The client establishes `Some(value)`.
   `assert_unchecked` requires
   its Boolean argument to be true. `Vec::len` explicitly establishes the condition
   before the production `intrinsics::assume`. No allocator call occurs in either
   target. Allocation validity, identity and storage permissions enter with the
   valid Vec and are returned or temporarily held in the restoration protocol.
   The compiler's evaluation of `T::MAX_SLICE_LEN` is trusted to agree with
   `MAX_SLICE_LEN_def` in the prelude.
5. **Explicit bridges.** The ordinary public harness imports Rust's implied
   `A: 'a` at one point on a successful nonzero-sized insertion without
   static backing, as explained in the [guide](README.md#scope-of-the-result).
   The [region checks](#checking-the-receiver-lifetime) depend on the
   pinned rustc dump format and the correspondence of the witness with
   the lifetime used by VeriFast. They add no axiom to that logic.
   The separate guarded harness assumes ownership includes a fraction of
   the allocator lifetime token. It establishes the inclusion from this
   resource. The scoped client starts with ordinary contents, lends a known
   fraction and recovers that fraction. This does not justify extending the
   guard to an arbitrary pre-existing borrow. The [conditional storage
   proof](#conditional-storage-support) accepts a fraction for any lifetime
   covered by the allocation. It needs that fraction only if the allocation
   contains bytes and lacks a static guarantee. The borrow and recovery
   rules come from the same pinned specifications.
   The fixed-parameter representation
   confines the safe-caller proof to a particular arbitrary `T, A`. It omits the
   separate proof of ownership under subtype coercions. Connecting that proof
   context to the actual type declaration is an external argument. The checker
   rejects a direct change of a struct declaration outside functions. The
   refinement matrix checks method changes within each representation.
   The additional functional proofs keep the exact type declarations. Their
   transfer to the public methods relies on the generator, compiler and MIR
   comparisons. They do not prove ownership transport under subtyping.
   The indexed check reuses the scalar helper with crate visibility.
   The type adds an invariant region marker. The ownership formula records
   the well-formedness condition on the allocator. Opening a mutable borrow
   supplies the relation between the two named regions. The witness can
   choose the allocator type lifetime before lending the vector. The
   [borrowed conversion](#indexing-the-value-behind-a-borrow) also
   names that lifetime under an existing loan by using `full_borrow_implies`
   in both directions and the checked strong closing rule. No retyping
   of heap addresses is assumed. The proof of `deliver` depends on the
   checked private push body and the same compiler and refinement
   comparisons as the other closed clients. This check relies on
   Rust well-formedness, the pinned lifetime rules and the driver's MIR
   comparisons. It adds no trusted helper. The indexed projection is outside
   the main refinement matrix. The [destructor check](#single-crate-destructor-client)
   refines changes to all six methods within that projection. The type
   declaration itself stays fixed on each side of the comparison.
   The [two-lifetime view](#shortening-both-lifetimes-on-the-covariant-declarations)
   relies on the same borrow rules and comparisons. Its transfer proof
   uses the existing thread transfer rules for the allocator and element
   owners. No new trusted contract is required.
   The [repeated exchanges](#repeated-replacement-through-one-slot)
   use the same release contracts for `mem::replace`, `Option::take`,
   `Option::unwrap` and explicit `mem::drop`. The loop also uses
   `div_rem_nonneg` and `div_rem_nonneg_unique` from the pinned prelude.
   The adapter and both helper bodies are checked in the same crate.
   The [direct loop](repros/slot_many.rs) uses the same primitives
   and the existing tracked borrow rules with no new trusted helper.
   The [deferred proof](#returning-the-protected-slot) checks two private
   copies of push. The four supplemental refinements compare the generated
   methods within each declaration. Relating the alternative contracts and
   the safe callers to the public calls relies on the generator and rustc
   MIR comparisons. Neither comparison proves that the protected loan
   entails the ordinary public reference contract. The additional
   value proof compares the same compiled callers with only their
   checked names normalized. Its intermediate functions have explicit
   resource contracts and the outer function has a safe prototype.
   The private witness uses a proved lifetime-shortening rule.
   The consumer and lender also rely on the
   translator's identity rules for `ManuallyDrop::new` and `deref_mut`,
   typed `ptr::read` and the standard specification of `mem::replace`.
   The [closed borrow proof](#calling-with-a-closed-borrow) uses the pinned
   `full_borrow_implies` rule with both implications checked. It reuses
   the same borrow, access and replacement specifications. The independent
   and covariant runs also rely on the MIR comparisons and refinement
   checks to relate private copies to the public calls. No new trusted
   rule is used.
6. **Reference semantics.** The [release disclaimer](https://github.com/verifast/verifast/blob/26.10/tests/rust/README.md)
   describes incomplete alias checking. The [translator](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_translator/vf_mir_translator.ml#L3241)
   treats mutable reference creation as address formation. No flag ignoring
   shared reference creation was used. The explicit pointer facts, linear
   permissions, returned-address test and full-borrow proof cover the model's
   obligations. This leaves Rust retagging and a complete aliasing model open.
7. **Unwinding and contract reuse.** The abort pass verifies every selected
   body and the clients. It wraps each bare `call()` result used in an outcome
   match as `returning` to match the pinned tool's abort-mode interface. The
   unwind pass uses VeriFast's actual outcomes. It follows the potential unwind
   from `NonNull::cast`, although [the implementation](../../../../library/core/src/ptr/non_null.rs#L558)
   is just a cast and transmute. On push the compiler-generated cleanup drops the
   pending input before restoration. The main MIR checks restrict implicit
   destruction to [terminating secondary panics](#destructor-unwind-coverage).
   The [inlined checks](#inlined-control-flow) rely on the pinned
   rustc MIR, the Python block comparison and the mapping of the
   length, capacity, offset and slice limit to `inlined_limits`.
   Their conclusion about the compiled control flow is independent
   of the source proof. No cast contract is changed.
   On pop the decrement precedes the modeled cast unwind.
   The proof rejoins the spare slot and relinquishes just the last ownership.
   See [Unwinding](README.md#unwinding) for the resource accounting.
   The pinned translator cannot use `T::MAX_SLICE_LEN` directly in a scalar
   comparison when checking unwind. The private constant function
   `max_slice_len__VeriFast_wrapper<T>()` is inlined by refinement. All three abort
   proofs check its body, including the zero-sized case, using `MAX_SLICE_LEN_def`.
   The main unwind proofs import exactly its checked contract via `-extern_spec`.
   The driver verifies that both versions of the helper's MIR in each panic
   mode only assign the constant and return. This rules out calls, panics,
   drops or other unwinding edges under the compiler model. The cross-pass
   argument relies on rustc and the driver. VeriFast checks the body and
   prototype of `Vec::len` under both panic strategies. No `assume_correct`
   directive occurs in any Vec run.
8. **Supplemental coercions.** The [allocator client](#by-value-covariance)
   uses the pinned `Allocator_full_borrow_content_`, sharing, reference
   initialization and `Allocator_share_mono` rules. The two Rust coercions
   rely on `produce_type_interp` in a lemma limited to real callers.
   Both clients rely on the translation of `ManuallyDrop::new` and the
   driver comparisons with public calls. The field client reuses
   `full_borrow_mono`, strong borrow closure, the ordinary conversion
   of a slot at an allocation lifetime to a full borrow and the same
   ghost cells as the main round trip. `apply` and `scope` use the
   pinned `Option::take` and `Option::unwrap` contracts. The unwind client also
   uses the translator's identity rule for `ManuallyDrop::deref_mut` and
   the typed `ptr::read` operation for the input and result aggregates. The reference prefix diagnostic
   uses `close_ref_mut_own` and the ordinary typed byte conversions.
   The [zero-sized conversion](#zero-sized-prefix-conversion) uses
   [`NonNull_upcast` and `NonNull_new_as_ptr`](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L636-L650)
   for the typed pointer and its reconstruction. These are the pinned
   specifications of the pointer projection and its inverse. The proof
   relies on the standard [stack](https://github.com/verifast/verifast/blob/26.10/bin/rust/prelude_core.rsspec#L327-L334)
   and [allocation-lifetime](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/points_to_at_lifetime.rsspec#L114-L135)
   byte conversion rules to read and restore the initialized values.
   It uses real-caller type interpretations, `own_mono` for the individual
   owners and `Allocator_upcast` for the allocation identity. It reuses
   the main scalar contract for unwind. The owned client additionally
   relies on the existing translations of `ManuallyDrop::new` and
   `DerefMut::deref_mut` and the typed `ptr::read` and `ptr::write`
   operations. Rustc MIR checks the order of the moves and the absence
   of cleanup drops. These checks do not model general Rust retagging.
   The [mutable-reference client](#shortening-stored-mutable-references)
   also relies on these translations, ordinary pointer addition and casts,
   `full_borrow_mono`, `close_ref_mut_own` and the existing rules for
   trading an allocation lifetime token. It uses the pinned
   [`size_of` and `align_of` contracts](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L395-L412)
   to check the layout at the call site. The client receives the source
   full borrows and lifetime inclusion from the caller. The separate
   conclusion that the comparison reduces to true relies on the pinned
   rustc optimizer and MIR checks. VeriFast checks both exits.
   No rule for decoding unchanged bytes at the shorter lifetime is imported.
   The [one-slot proof](#keeping-the-prefix-with-the-caller) uses the same
   comparison, typed header read and write, the existing alignment lemma,
   arithmetic and the prelude's list repetition and natural-number rules.
   The driver compares executable tokens and MIR and binds the unwind
   recovery lemma to the checked caller postcondition. It uses standard
   separation logic to keep the original prefix outside both calls.
   The [public version](#recovering-the-full-vector-contracts) reuses the
   conditional backing proof, original signature check and full receiver
   rules. Both array adapters and all four postconditions are checked.
   No further trusted rule is added.
   The [single-operation view](#checking-storage-for-one-operation)
   also uses the pinned ghost cell, strong full borrow and reborrow
   rules. The record is private to the loan. The checker verifies
   the private helper that creates the local view.
9. **Supplemental crate boundaries.** The [construction](#construction-with-a-named-lifetime),
   [direct calls](#direct-calls-with-cleanup), [forwarding](#forwarding-the-reference),
   [scoped storage](#scoped-storage-on-an-existing-vector) and
   [allocator unwind](#by-value-covariance) checks generate external
   interfaces for their test clients. Each relies on its driver and
   rustc to match types, ghost parameters, preconditions, retained resources
   and both outcomes. VeriFast checks each side separately. No main proof or
   refinement depends on these interfaces. The direct calls also use
   the pinned options, default structural ownership and implicit drop
   rules. The two imports of `unpack` come from checked lemmas.

10. **Returning caller.** The [one-crate proof](#returning-both-values-in-one-crate)
    imports `route.rsspec` in both passes. VeriFast checks the prototype
    against the implementation with `safety_proof` in the first pass.
    The second relies on that check. The driver enforces identical header
    bytes, matching Rust bodies and identical printed MIR. This composition
    depends on the driver and compiler. The helper uses ordinary raw pointer
    casts, checked predicate conversions and the prelude's tuple operations.
    It inherits the scope of the indexed proof, the scalar contract and
    the reference and destructor qualifications above.

11. **Temporary loan.** The [lender](#lending-from-an-ordinary-borrow-twice)
    uses the same two-pass argument for `lend.rsspec` with a checked
    ordinary vector predicate. This relies on the driver, the pinned
    function lifetime and token trade rules, tuple and option operations,
    compiler cleanup and the reference semantics above. The extra Rust
    bound checks are independent of both VeriFast passes.

12. **Returning the ordinary loan.** The [two passes](#returning-the-ordinary-loan-and-both-values)
    import `scoped_entry.rsspec`. Its implementation proof, matching
    interface bytes, Rust source and MIR comparisons are required by the
    driver. The proof uses the lifetime, ghost cell, pointer, tuple,
    option and cleanup rules listed above. The only invocation of the
    private adapter instantiates the pointer type with the same Vec.

13. **Closed slot conversion.** The [proof](#converting-a-closed-slot-loan)
    uses `full_borrow_implies`, `full_borrow_split`, lifetime token
    trades and their inverses, intersection and loan end rules from
    `lifetime_logic.rsspec`. It relies on `open_points_to_at_lft` and
    `close_points_to_at_lft` from `points_to_at_lifetime.rsspec` for
    typed access and return of the exact storage fraction. It also uses
    the existing byte conversion, static token, reference contents,
    ghost cell and `mem::replace` specifications. Both directions of
    the conversion are proved in the harness. No new external
    specification or axiom is added.

14. **Repayment.** The [lender proof](#recovering-a-hidden-storage-fraction)
    uses the preceding rules plus allocation, agreement and disposal
    of fractional ghost cells from `ghost_cells.rsspec`. It uses
    `borrow_end` with proof that the lifetime has ended. The client
    uses the same `Result` and structural ownership rules and the
    checked push contract. The record carries a logical fraction.
    It cannot manufacture a lifetime token. No new axiom or external
    helper contract is used.

15. **External reservation.** The [two checks](#keeping-the-claim-across-both-calls)
    reuse the `scoped_entry.rsspec` contract and require another
    implementation proof for the new `perform` body. They inherit
    the interface, source, MIR, reference and cleanup qualifications
    in items 12 through 14. The call token is split with ordinary
    fractional permissions. `prepare` and `settle` are verified
    lemmas. There is no new external specification.

16. **Direct slot delivery.** The [handoff](#returning-the-loan-from-push)
    reuses the same checked interface, the strong borrow rule, ghost
    cells and the closed slot conversion. Both `lend_slot` and `forget`
    have verified bodies. The elided region is obtained as described
    below and checked independently on both sides of the call. No
    external specification or assumption was added.

17. **Shared slot contract.** The [one-slot proof](#one-slot-contract-for-both-callers)
    uses the same strong borrow rule, lifetime intersection, ghost
    cells and checked adapter interface. VeriFast checks both conversions
    to the common input and the recovery lemmas. This adds no trusted
    specification or assumption.

18. **One-pass ordinary caller.** The [scoped slot proof](#returning-the-ordinary-loan-in-one-pass)
    reuses the tracked borrow, `Option::take`, `Option::unwrap`, the
    storage token trade and the checked scalar contract on unwind.
    Both uses of `activate_slot` rely on `frac_borrow_lft_incl` for
    expiring storage of nonzero-sized elements. The public conversion
    uses `full_borrow_at_lft_to_full_borrow`. The exact worker uses
    the existing `borrow`, `borrow_end`, typed storage and zero-sized
    cell rules. There is no separate adapter contract, new trusted
    lemma or additional assumption.

19. **Nested replacement.** The [paired loan](#reborrowing-the-slot-for-replacement)
    uses the existing `full_borrow_implies` and `full_borrow_split`
    rules, storage access, token exchange and zero-sized cell conversion
    from the [closed slot proof](#converting-a-closed-slot-loan).
    The ordinary caller creates and ends both local lifetimes. No new
    primitive, trusted lemma or caller interface was introduced.
20. **Further targets.** The [abort-only targets](#further-targets-under-abort)
    add the audited Global allocator axiom and two cuts before nested
    panic helpers. The release's proof uses the same cut in `swap_remove`.
    The targets rely on the pinned `ptr::copy` contract, including its
    overlapping case, on `drop_in_place`, and on the `vals__of_u8s__take`,
    `take_append` and `drop_append` rules.

## Checking the receiver lifetime

### Rust borrow checking

The [runner](check.py) now checks the allocator witness **before**
each ordinary public VeriFast run. The [region checks](regions.py)
use `-Zdump-mir=push_within_capacity -Zidentify-regions`
`-Zdump-mir-exclude-pass-number` alongside `-Zunpretty=mir`. A fresh
dump directory is required for every input and panic mode. The test
compares the complete non-lexical lifetime (NLL) dump for push across
the production modules, their annotated versions and the fixed-parameter
harness. Only source spans in `vec/mod.rs` and crate-local definition
numbers are normalized. The type arguments, method names, regions,
constraints, inferred values, loans and basic blocks must agree.

Rustc prints the two regions for the receiver and result separately.
The script requires constraints in **both directions** between each
and the same local signature region. Starting from the pointer copied
to `ptr::write`, it follows the three mutable references to the `Ok`
field. Each inferred region must cover the whole receiver lifetime.
The `Ok` operand must enter the return place through a normal return
constraint. These are checks on the compiler output. They cannot
establish permission to dereference the raw pointer. The VeriFast
body and loan proofs address that obligation.

A separate covariant copy adds the local item `fn outlives<'k, B: 'k>() {}`
and a use of the function item without a call. Rustc must compile all
three versions below and produce identical executable MIR to the
annotated methods. The added item is absent from every VeriFast input.

| Type-only use | Borrow-checker result and required decision |
| --- | --- |
| `outlives::<'a, A>` | Accept. The type is `A`. The instantiated region and type annotation are mutually constrained. The annotation and signature region are also mutually constrained. |
| `outlives::<'_, A>` | Reject. Rustc inferred only the location of the item use, `bb0[1]`. |
| `outlives::<'a, T>` | Reject. This checks the element instead of the allocator. |

Both rejected alternatives passed rustc. The new comparison catches
them before the ordinary proofs can rely on the witness. The existing
`'static` and overlapping borrow controls must still fail in rustc.
In a separate test, the comparisons rejected 24 changes to the saved
dumps across both modes, including lost constraints, a changed write
pointer, shortened liveness and a different return operand.

The driver also checks the actual prototype trace by source location.
Each mode must show three calls to `lend_slot` followed by the mutable
reference conversion. Static storage uses `static_outlives`. Nonzero-sized
storage with no static guarantee uses the one allocator premise and
transitivity. The zero-sized case needs neither. Deleting or duplicating
the selected events at each of five sites in a saved abort trace failed
this check in all ten trials. The mapping of the Rust outlives bound to
`lifetime_inclusion` remains external to VeriFast.

### Original elided signature

Run `VF_VEC_JOBS=8 bash repros/elided.sh` here after setup. The
[driver](repros/elided.py) keeps the production signature
`pub fn push_within_capacity(&mut self, value: T) -> Result<&mut T, T>`.
Removing annotations and splitting on whitespace must recover the
original method including its body. The [conditional storage proof](#conditional-storage-support)
supplies the same preconditions, slot permission and restoration rule
as in the named check. All supplemental verification invocations omit
`-allow_assume`. The ordinary comparison input still contains the separately
audited bound. The fixed-parameter and conditional storage qualifications
continue to apply.

The [pinned exporter](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_exporter/src/lib.rs#L1235-L1237)
names an anonymous late-bound region from a definition index. The test
first binds `k` from the actual receiver's full borrow. Giving it a
new ghost name with `let_lft` proves equality of lifetime values but
fails at the expected `Result_own` chunk. The
[prelude](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/general.rsspec#L335-L340)
supplies `lft_of(typeid_of_lft(k)) == k`. This does not give the reverse
identity required by the reference type inside `Result`.

The driver accepts only the generated identifier matching `'__` followed
by digits in that specific diagnostic in the push prototype. It runs
VeriFast again with a fresh proof that checks equality to the incoming
`k` and uses that identifier for both reference and result ownership.
No diagnostic supplies a fact or a permission. A third check tries to
close the inserted element as a `'static` reference. It must fail at
the missing full borrow for the slot address.

For each mode the named and elided versions match on all eleven selected
methods in printed MIR and on the complete normalized push NLL dump.
The elided version separately matches production push in executable MIR
after normalizing just the impl span. An initial comparison used
`-Zidentify-regions` on one side only. Rustc printed `&'_` in place of
`&`. The final comparison uses the same flags on both sides.

The supplemental run on the Windows checkout under WSL took
**145.7 s** with **542,140 KiB** maximum child RSS. Both public bodies,
their prototypes, the nine accessors, the ordinary and exact clients,
and the restoration lemmas passed. Extending the slot to `'static`
failed as required in 24.5 s.

| Panic mode | Rebinding rejected | VeriFast | Refinement |
| --- | ---: | ---: | ---: |
| abort | 23.8 s | 1,065 statements in 24.2 s | 46.2 s |
| unwind | 25.3 s | 1,118 statements in 25.6 s | 45.0 s |

## Inlined control flow

The source proofs account for unwind from `NonNull::cast`. The
[additional check](inlined.py) asks where the pinned compiler can
actually transfer control out of the generic methods. It runs in
`verify.sh` and keeps the existing source proofs, cleanup obligations
and refinement checks.

### Compiler input

For both `original` and `body_unwind`, rustc emits MIR with
`--edition 2024 -Awarnings -C panic=unwind -Zmir-opt-level=2`
`-Zinline-mir=yes -Zinline-mir-threshold=1000 --crate-type=lib --emit=mir`.
Each input is compiled once with `-C overflow-checks=yes` and once with
`-C overflow-checks=no`. Rustc receives the generic methods before
monomorphization. The original source supplies two bodies. The
covariant projection supplies two public bodies and both private
functional copies. The four compiler runs check twelve bodies in all.

The checker requires an inlined `NonNull::<u8>::cast::<T>` scope
and compares **every basic block** to the expected instructions,
operands and successors. It normalizes local and block numbering
while preserving each use, both argument positions on push and the
return place. The pinned compiler prints two final uses in pop as
`move` on the original and `copy` with the named temporaries. Each
input must have its expected form. A new call, cleanup block, changed
pointer offset or unexpected successor fails the comparison.

### Conditions proved from the receiver

The [lemma](inlined.rs) takes `Vec` and the initialized array at
the allocation lifetime. It calls `Vec_inv` and opens the actual
`RawVec` and `RawVecInner` predicates. Zero size gives `usize::MAX`.
Otherwise capacity is the stored `UsizeNoHighBit` value. Both copies
call the lemma at entry, and the runner checks the source locations
of both calls in the verbose VeriFast log. The lemma gives back the
unchanged vector and ordered array. During the proof, splitting at
zero offset could rejoin two chunks at the same address in the
opposite order. The proof now handles length one and zero-sized
elements directly and only splits at positive byte offsets.

| MIR operation | Reason checked by VeriFast |
| --- | --- |
| Pop on length zero | The MIR returns `None` before arithmetic or a slot read. |
| `SubWithOverflow` or `Sub` | The nonempty branch has `n - 1 >= 0`. |
| `assert_unchecked` followed by the first compiler `assume` | `n - 1 < cap`. The optional precondition check receives this same boolean. Its call has `unwind unreachable`. |
| Second compiler `assume` | `n - 1 <= MAX_SLICE_LEN::<T>()`. The length accessor emits this condition. |
| Pointer offsets | The prefix provides the end address for push and the address of the last element for a nonempty pop. Both byte offsets fit in `isize`. |
| Push at capacity | The MIR returns `Err(value)` before writing or incrementing. |
| `AddWithOverflow` or `Add` | `n != cap` together with `n <= cap` gives `n + 1 <= cap <= usize::MAX`. |

The two `assume` instructions are compiler operations present in the
original program. The lemma proves both propositions without a ghost
assumption. The source proofs separately check alignment, ownership,
initialized reads, spare storage, the exact returned values and the
mutable loan.

In these MIR bodies the cast is a pointer conversion with no unwind
edge. With checked arithmetic, the only `unwind continue` edges are
on the two overflow assertions. Their failure conditions contradict
the bounds proved above. Without overflow checks neither body has
an edge that propagates a panic. This conclusion depends on the
pinned rustc output, the Python comparisons and the correspondence
between field accesses and the VeriFast predicates. It is specific
to these compiler configurations. It does not establish compiler
correctness or exclude undefined behavior on its own. The main
proofs still account for the broader unwind behavior allowed by the
pinned specifications.

### Independent checks and limits

Three modified production projections must compile. Each changes the
MIR of both methods. The driver requires the intended new instructions
before it accepts the failure of the block comparison.

* Change both length steps to two. The checked arithmetic then uses
  `const 2_usize`.
* Change `<` to `<=` in pop and `==` to `!=` in push. The comparisons
  become `Le` and `Ne` respectively.
* Insert a conditional panic into the shared `RawVecInner::non_null`
  accessor. Pop acquires a propagating panic and push acquires a
  cleanup drop of the pending input.

Two additional VeriFast controls demand `n - 2 >= 0` and
`n + 2 <= usize::MAX` under the original guards. Each fails at its
assertion in `inlined_limits`. Length one and one remaining slot at
maximum capacity illustrate why these stronger claims do not follow.

The [separate cast diagnostic](repros/cast.sh) ran in 1.333 s on the
Windows checkout. It checks the source expression against
[the current implementation](../../../../library/core/src/ptr/non_null.rs#L558)
and adapts only the receiver, type names and qualification for the
`NonNull<u8>` input used here. It invokes VeriFast with unwind enabled
and without function filtering.

| Input | Result |
| --- | --- |
| `p.cast()` with `on_unwind_ens false` | The pinned library contract permits unwinding. VeriFast reports `Cannot prove false`. |
| Direct `transmute(p.as_ptr() as *mut T)` | The translator reports an actual `*T` where `NonNull<T>` is expected. |
| `NonNull::new_unchecked(p.as_ptr() as *mut T)` | VeriFast checks 43 statements including pointer equality and the absence of unwind under the constructor's pinned contract. |
| Pass a null pointer to the constructor | Rustc accepts the syntax. VeriFast rejects the nonzero address obligation at the call. |

At optimization levels 0 and 3, with overflow checks on, the first two
forms have the same one-block MIR after inlining. The constructor also
has that block at level 3. At level 0 it includes an extra non-unwinding
precondition check. The constructor is a diagnostic only. The driver
does not substitute it into the targets, strengthen the cast contract
or import the constructor proof as a refinement result.

The original one-crate construction diagnostic still needs the header
before implicit drop on the verifier's modeled cast unwind. An attempted
generic function pointer adapter to close the header met the pinned
restriction on taking the address of a function with type parameters.
The verified two-crate and explicit cleanup clients remain separate.

## Destructor unwind coverage

Run `bash repros/drop_edges.sh` here after setup with Python 3.11 or newer.
This diagnostic is separate from the positive proof crates. It uses the same pins as the
main suite, with `panic=unwind` and all unwind checks enabled.

**A successful check of an implicit drop is insufficient evidence that
VeriFast followed its panic path.** In the pinned [MIR translator](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_translator/vf_mir_translator.ml#L2916-L2960),
the `Drop` case emits a `drop_in_place` expression and continues at the
normal successor. It does not branch to the terminator's unwind target.
The [drop specification](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L597-L600)
requires ownership of the old value. Checking that permission remains
useful. The outcome of an explicit [`mem::drop` call](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L414-L417)
does propagate to the caller's unwind contract.

The [probe](repros/drop_edges.rs) uses four generic functions. The
ordinary contracts passed with 62 statements checked. The script then
replaces a single unwind clause at a time with `on_unwind_ens false`
in temporary files. It checks executable source equality. The table
records what happened to each intentionally false claim on 26.10.

| Rust operation | Unwind in rustc MIR | VeriFast result for the false claim |
| --- | --- | --- |
| Drop an owned argument at scope exit | `drop(_1)` can unwind to the caller | **Accepted. Missing check** |
| `mem::drop(value)` | Call can unwind to the caller | Rejected in `explicit` |
| `*slot = value` | On a destructor panic rustc writes `value` in cleanup, then resumes unwinding | **Accepted. Missing check** |
| `mem::drop(mem::replace(slot, value))` | The write precedes a call that can unwind | Rejected in `exchange` |

A separate `rustc --test` run supplies an element whose destructor
panics. It catches all four panics and checks that both slot operations
leave the replacement installed. This is a runtime witness for the
diagnostic only. The two operations order the write and the old
destructor differently. No equivalence between them is assumed. The
incorrect contracts never enter a proof crate. The diagnostic also
checks five mutations of the MIR guard's input using the two freshly
compiled methods. The full command took 5.030 s from the Windows
checkout under WSL.

**Impact on the targets.** The [main driver](check.py) now checks the
printed MIR for all eleven selected methods on the ordinary declarations
and the copies compared against them. It also checks the indexed targets.
The abort builds have no implicit drops in these bodies. In unwind mode
pop and the accessors have none. Push has one for its pending `value`
in a cleanup block, with `unwind terminate(cleanup)`. The proof checks
the ownership needed for this drop and restores the vector on the
continuing path. A second panic during this cleanup terminates execution.
There is no further caller state to restore on that edge. The checks
depend on the compiler's MIR and the usual termination semantics. They
do not establish a general theorem about unwinding destructors.

**Impact on the clients.** I also inspected the unwind MIR of the
three main client configurations. The basic round trips and
`safe_reborrow` have only cleanup drops with terminating secondary
panics. The direct clients `use_reference` and `use_values` also drop
the local `input` on normal return. The preceding `Option::take` leaves
it empty before the push call. Neither path refills it, so there is
no element destructor to invoke at that point.

Existing checks for missing ownership at
implicit destruction and compiler cleanup blocks remain relevant.
Earlier return-event counts alone cannot certify an implicit destructor's
unwind successor. The updated `discard` and `drop_job` clients call
`mem::drop` and have targeted no-unwind rejection tests. The new
[slot client](repros/slot_drop.rs) keeps the reference live over a
potentially unwinding explicit drop and checks recovery on that edge.
The [loop caller](repros/slot_many.rs) also checks explicit drop
unwind. The option overwritten on the loop back edge has already
been emptied by `take`.
The generic destructor bodies of the allocator and the elements, the
production Vec destructor, and arbitrary cleanup code following a
panicking implicit destructor remain outside the verified result.

## Pinned release probes

After the first successful setup, run the following separately from the repository
root. These small diagnostic files are outside the positive crate. The first four
commands invoking `vf` are expected to fail. The last three pass.

```bash
cd verifast-proofs/alloc/vec/mod.rs
vf="$HOME/.verifast/toolchains/verifast-26.10/bin/verifast"
args='--edition 2024 -Awarnings -C panic=abort'
"$vf" -rustc_args "$args" repros/variance.rs
"$vf" -rustc_args "$args" repros/lifetime.rs
"$vf" -rustc_args "$args" repros/cast.rs
"$vf" -rustc_args "$args" repros/max_slice_len.rs
"$vf" -ignore_unwind_paths -rustc_args "$args" repros/max_slice_len.rs
"$vf" -ignore_unwind_paths -rustc_args "$args" repros/cast.rs
"$vf" -rustc_args "$args" repros/reference.rs
```

* [Variance](repros/variance.rs) reduces the failed `Vec_own_mono` obligation to a
  covariant pointer and a length bound. `Cannot prove ... upcast(get_Prefix_len(v))
  ... <= std::mem::MAX_SLICE_LEN(T1_typeid)` persists. The existing `own_mono`
  and `Allocator_upcast` do not transport the numeric bound, layout, or typed
  array-at-lifetime chunks. The [variance discussion](https://github.com/verifast/verifast/issues/610)
  and upstream `assume(false)` placeholders are reasons to keep this obligation
  visible. The probe demonstrates a missing derivation in this setup. Other
  encodings might allow a proof.
* [Lifetime](repros/lifetime.rs) fails the prototype check of a safe identity
  function at `lifetime_inclusion` even with explicit `T: 'a`. Removing only
  that condition passes. The pinned [outlives translation](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_translator/vf_mir_translator.ml#L1728)
  collects relationships between regions. The
  [verification engine](https://github.com/verifast/verifast/blob/26.10/src/verifast.ml#L3357)
  provides a shorter function lifetime. That suffices to access storage during
  either body, but cannot justify the returned loan's whole lifetime.
* [Cast](repros/cast.rs) fails with `Cannot prove false` on `p.cast()` with
  unwind checking, even under `-C panic=abort`. Ignoring unwind alone makes
  the probe pass. This isolates the missing no-unwind postcondition encountered
  in `RawVecInner::non_null`. No local primitive contract was substituted.
* [Maximum slice length](repros/max_slice_len.rs) isolates the `fn_outcome<usize>`
  versus `usize` error with the constant alone. The [translator](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_translator/vf_mir_translator.ml)
  emits a function call in the position of a scalar, without unpacking its
  outcome. Ignoring unwind paths passes this probe.
* [Reference](repros/reference.rs) succeeds with an ordinary points-to resource
  and identical address. It demonstrates the mutable-reference translation
  independently of Vec. It does not establish a safe API for raw pointers.

Run `bash repros/obligations.sh --small` from the proof directory after
setup to exercise both small examples without staging alloc. Omit
`--small` to include the full module diagnostics.
The 2026-12-21 repeat of `bash repros/obligations.sh --small` took
3.293 s on the shared checkout. The [region probes](repros/regions.rs)
run with unwind enabled. The
positive run checks 63 statements, including the bodies and prototypes of
`tagged` and `shorter` and four lemmas. Each failure check uses a fresh
copy of the same executable Rust.

* From `'b: 'a` and the original full borrow, `shorter` returns a valid
  `&'a mut T` at the address of the supplied `&'b mut T`. Even after
  `full_borrow_mono`, separate assertions of equal size and equal alignment
  fail in this same body. The [pinned type encoding](https://github.com/verifast/verifast/blob/26.10/src/verifast1.ml#L599-L604)
  includes the lifetime in `ref_mut_typeid`. Checking a safe coercion of
  one value leaves the layout facts for transporting an array open.
* `shorten_prefix` takes an initialized array of `&'b mut T` and one full
  borrow for each reference. It proves ownership of all the corresponding
  shorter references in order. The proof uses induction on the array with
  no length bound. `shorten_slot` converts the initialized cell to bytes,
  shortens its single borrow, closes ownership at `'a` and restores the
  original storage at `'b`. Skipping the first conversion of the borrow
  leaves `full_borrow('a, ...)` missing. Skipping the tail leaves `foreach`
  missing. This check starts with explicit full borrows. It does not open
  an arbitrary opaque reference ownership predicate.
* A third mutation supplies size and alignment equality to `shorten_slot`.
  It obtains the original decoding from the initialized slot using
  [`to_u8s__at_lft`](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/points_to_at_lifetime.rsspec#L114-L120).
  After the ownership conversion, `of_u8s_::<&'b mut T>(bs) == some(p)`
  holds. Replacing `'b` with `'a` in an additional assertion fails.
  This isolates the decoder even for a particular legal Rust coercion
  without using the generic `upcast` function. The positive proof keeps
  the array at its original type. The [later client](#shortening-stored-mutable-references)
  changes its type using actual typed writes.
* From `&'a mut Tagged<'b, T>`, VeriFast proves `'b: 'a`. Even with the
  marker `PhantomData<&'b T>`, adding the logical counterpart of `T: 'b`
  fails in that same prototype. This is the distinction used by the
  reborrow proof. `Loan.own` records the outer lifetime's inclusion in
  the lender's chosen region when the element has nonzero size.
* Starting with `Allocator::<&'a A>`, [`Allocator_inv`](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L1108-L1110)
  proves inclusion of `lft_of_type::<&'a A>()` in the allocation lifetime.
  Adding the corresponding assertion about `'a` itself fails. Taking a
  reference to the allocator would still leave a type-to-region step.
* `produce_Allocator_Global` followed by `Allocator_inv` proves that the
  type lifetime of `Global` fits in `Global_alloc_id.lft`. Substituting
  `'static` in the lemma's postcondition fails. The prelude leaves this
  allocation ID abstract. No equation for it was added.

The [scoped caller](repros/scoped.rs) borrows `T` for `'a` and has an
independent type parameter `A`. The script inserts the actual
`lend_allocator`, `end_child` and `recover_allocator` lemmas from
[`reborrow.rs`](reborrow.rs). The example verifies with 71 statements
including its safe prototype, without `-allow_assume`, `-skip_specless_fns`
or `-ignore_unwind_paths`. It proves inclusion for a child lifetime even
when there is no reason to infer `A: 'a`.

* Moving the inclusion assertion before the loan fails for the child.
* Asking for the parent inclusion after lending for the child also fails.
* Lending for the parent and deriving inclusion for the child succeeds
  up to recovery. The parent death token is missing.
* Rustc independently rejects an `A: 'a` witness with E0309 for `&'a mut T`.
  Changing the receiver to `&'a mut (T, A)` makes the witness compile.
  These compiler controls do not enter either VeriFast proof.

The script also checks three expected failures in the full staged modules.
None of these diagnostics uses `-allow_assume`. The full script exited 0
on the shared checkout under WSL in **70.1 s** with **327,608 KiB**
maximum child RSS, including the layout and prefix checks. On
2026-12-21 the rerun alongside the four-client tracked loan check
took 80.691 s and reproduced all three failures below.

* With the marker present, replacing the Rust outlives assumption by an
  assertion fails for a nonzero-sized slot without static backing. The missing relation is
  `lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))`.
* Removing the marker with the user-defined type interpretations in place
  requires `Vec_own_mono` and `RawVec_own_mono`. For the diagnostic the
  script takes just the two lemma statements from the pinned example. It
  opens the actual ownership predicates, obtains the invariant and tests
  one necessary fact in each. VeriFast cannot establish
  `sizeof(T0_typeid) = sizeof(T1_typeid)` in `RawVec_own_mono`. The two
  parameters have the required subtype relation.
* To reach the second failure after the first stops verification, the
  diagnostic uses `-focus` on `Vec_own_mono`. VeriFast cannot establish
  `upcast(get_vec::Vec_len(v)) = get_vec::Vec_len(v)`. The prelude's
  [upcast and ownership declarations](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/general.rsspec#L342-L348)
  do not give identity on a field of unchanged type. These are failed
  proof steps, not counterexamples to Rust subtyping. No positive run
  uses `-focus`.

For an independent Rust variance control, run `bash repros/variance_loans.sh`
from the same directory after setup. The script compiles
[`safe_reborrow`](reborrow.rs), [`round_trip`](round_trip.rs) and both
[direct clients](direct.rs) on the production modules and in the
fixed-parameter proof crate. Each caller's entire printed MIR matched
in both panic modes without normalization. A push unwind drops the
unused replacement. A pop unwind drops the value displaced by
`mem::replace`. The direct clients also drop the empty option.
Adding `x.pop()` immediately before using the live slot in `use_reference`
failed with E0499 on the production declarations. The script took 38.803 s.

An independent comparison included the sibling indexed declaration
on the proof side. Only the `vec::` qualification of the two calls
needed normalization. Mutating a return in either direct caller in
either panic mode failed the MIR comparison. Removing the cleanup
drops in both copies also failed the unwind check.

The script adds [two lifetime coercions](repros/variance_loans.rs)
to a temporary copy with the original Vec and RawVec modules. Rustc accepts
shortening both lifetimes before the loan (exit 0). Attempting to shorten either
the element or allocator lifetime **through** the mutable receiver gives two
invariance diagnostics (exit 1). The script checks these results. This supports
the fixed-parameter scope of the method proofs but leaves the by-value ownership
transport obligation open.

That script also checks [the typed view](repros/loan_traits.rs) using rustc.
Shortening its lifetime, sending it when both components are Send and using
both methods in `via_view` compile. The generic `via_view` needs no Send
bounds. Enabling `invalid_view` must produce a lifetime extension failure,
two E0277 errors for missing Send bounds and E0499 for using the receiver
while the slot is still needed. The separate `invalid_reborrow` run
requires rustc to reject returning a slot for `'b` from a borrow at `'a`
and to report E0499 for a second mutable use of the same view. The positive
`borrow_view` returns the slot for `'a` with no explicit outlives clause.

## Indexing the value behind a borrow

The [earlier witness](index.rs) converted owned values. The new
[proof](repros/receiver.rs) covers a vector that is already borrowed.
It uses the original pointer throughout. There is no cast of a
`*vec::Vec<T, A>` to a `*indexed::Vec<'r, T, A>` and no claim that
the two declarations have identical layouts.

**What the index means.** For the ordinary pointer `x`, `named` holds
`*x |-> v` and indexed ownership of the logical value `tag(v)`.
The tag retains the same buffer and length. Its only additional
condition is `lifetime_inclusion('r, lft_of_type::<A>())`. The
index `'r` and the borrow lifetime `k` are independent.

* `name_value` and `forget_value` apply the earlier checked
  `give_index` and `remove_index` lemmas to the initialized prefix,
  individual owners, spare slots and original header.
* `name_borrow` applies `full_borrow_implies` with both implications
  checked. The conversion of the closed loan needs no token for `k`.
  `read_index` uses a fraction of that token to open the indexed
  borrow. It extracts the pure allocator fact and restores an ordinary
  closed loan with a checked inverse for any future value.
* The safe function `existing` starts with the generated receiver
  permission. It trades half its function token to name the allocator
  type lifetime itself. Reflexivity supplies the index condition. It
  restores the complete original permission, repays the trade and
  returns the exact same reference. Rustc prints only a copy of the
  argument into the return place and a return.

**Using the index.** `Borrowed<'a, 'r, T, A>` contains the actual
`&'a mut Vec<T, A>` and two markers. Its ownership is just the full
borrow of `named`. It is local to the thread. Shortening `'a` preserves
the index `'r`. The safe `deliver` function requires `'a: 'r` and
returns `Result<&'r mut T, T>`. The receiver supplies coverage by the
allocator, and the lifetime clause supplies coverage by the borrow.
After reading the index, `deliver` calls the [closed](#calling-with-a-closed-borrow)
private copy of push. The checked `grant` lemma converts its protected
slot for the entire requested interval. On rejection the input is
returned with its ownership. An unwind restores the receiver.

The safe `exchange` function takes a plain `&mut Vec`. It chooses
`func_lft` as the index, so the two inclusions come from the pinned
function lifetime rules. It calls `attach`, uses the returned reference
in `mem::replace` and gives the displaced value to its caller. The safe
`use_plain` function ends the child before pop. It also recovers the
parent after either modeled unwind. The option temporaries dropped on
normal paths are empty, including the old output option when assigning
the new answer. The [implicit destructor limitation](#destructor-unwind-coverage)
still applies. The exact identities in the vector are checked separately
by the [tracked loan proof](#tracking-the-inserted-value-through-one-loan).

The private `unsafe fn attach` packages the reference with its markers.
The pinned translator reported `Unbound variable ''access_typeid'` at
the reference field if the block-local lifetime appeared directly in
the view at the call. Giving the adapter named lifetimes works.
Its precondition, both postconditions and body are checked. The driver
derives its clauses from `deliver` by changing the receiver expression
only. `exchange` proves the precondition using `name_borrow`.

**Limit.** The proof can name the type lifetime for an arbitrary
incoming borrow. To use it for the slot it also needs coverage of the
chosen access interval. Rustc's inference for the ordinary receiver
does not transfer automatically into that last VeriFast obligation.
This test does not retype an existing reference, supply an allocation
token in ordinary ownership or establish by-value covariance.

### Checks on the borrowed receiver

Run `VF_VEC_JOBS=6 bash repros/receiver.sh` in the proof directory
after setup. The [driver](repros/receiver.py) checks both production
snapshots. It uses the fixed-parameter declaration with ordinary
ownership, public pop, a private push with explicit preconditions and
the sibling indexed declaration. Both proof runs omit `-allow_assume`.
The shared scalar contract is checked with abort before use on unwind.
The totals below include the shared methods and lemmas.

| Mode | Statements | Proof | Refinement |
| --- | ---: | ---: | ---: |
| Abort | 1,494 | 27.4 s | 50.6 s |
| Unwind | 1,525 | 30.9 s | 50.3 s |

The WSL run on 2026-12-21 took **161.7 s** with **611,064 KiB** maximum
child RSS. It overlapped with the main Vec rerun.

The two refinements cover the ordinary public methods, the private
push, the six indexed methods and the RawVec accessors. Within each
crate the private push has identical MIR to public push after removing
the name prefix. All five client bodies match a separate compilation
on the production declarations and public calls, allowing just that
same name change. Inserting a pop before the replacement fails with
E0499 on those declarations.

The pinned `rustc_dump_variances` test attribute reports Vec and RawVec
covariant in both parameters on the production declarations and
invariant on the proof declarations. In both crates `Borrowed` is
covariant in `'a` and invariant in `'r`, `T` and `A`. The driver checks
the diagnostics on all three declarations by file, source span and
reported variance. This is independent of the VeriFast shortening proof.

All 14 ghost mutations use unwind checking. The runner compares
executable tokens, checks the first error and requires the intended
function in the diagnostic.

| Mutations | Rejected claim or missing permission |
| --- | --- |
| `no_remove`, `no_inverse` | The ordinary value and the indexed inverse must both be restored. |
| `header_alias`, `borrow_twice` | A closed borrow gives no free header or second indexed loan. |
| `invent_bound`, `outer_bound` | Naming the type lifetime or the call lifetime cannot establish the allocator bound for the parent. |
| `no_restore`, `no_receipt` | The original receiver and the function token must be returned. |
| `no_grant`, `too_long`, `slot_alias` | The result needs an exclusive loan for the requested interval. Neither longer access nor a simultaneous header is available. |
| `no_index` | The adapter requires the borrowed value with its actual index. |
| `live_parent`, `lost_cleanup` | The child must end before using the parent. Cleanup must restore its exact token fraction. |

## Shortening both lifetimes on the covariant declarations

The [borrowed view](repros/covary.rs) keeps the original covariant
`Vec` and `RawVec` declarations. An ordinary `Loan` contains a real
`&'a mut Vec<T, A>` and two markers. Its ownership is just a closed
borrow of the header, buffer, initialized prefix, element owners and
spare slots. `Borrowed<'a, 'r, T, A>` adds a marker for the requested
access lifetime. No pointer changes type.

1. `existing` attaches and removes a name for the allocator lifetime
   inside an ordinary loan. The postcondition gives back the same
   address, loan and token fraction. This step works for arbitrary
   incoming lifetimes.
2. The new view hides an upper bound `u`. Its owner knows that `'r`
   fits in `u`. Under the closed borrow for `'a`, the contents include
   the fact that `u` fits in `lft_of_type::<A>()`. `Borrowed_own_mono`
   shortens the outer loan and the access lifetime independently.
   `Borrowed_send` proves both directions of the change of owner with
   `send_contents` under the usual `Send` bounds. The vector methods
   themselves need no `Send` bound.
3. The safe function `shorten` returns the same pointer with shorter
   lifetimes. `overlap` has unrelated inputs `'a` and `'r`. It chooses
   a common subregion `'s`, shortens the access lifetime and calls
   `deliver`. The latter opens the named borrow and checks the inverse
   needed to restore an ordinary loan. On success it obtains an exclusive
   `&'s mut T` through `grant`. A full vector returns the owned input.
4. In the direct branch `exchange` uses its function lifetime for access. The caller supplies
   the two inclusions to `attach`, whose body constructs the view and
   calls `overlap`. On success `exchange` uses `mem::replace`. The lender
   `use_plain` ends the child loan before pop. Recovery also runs on
   modeled unwind. This checks access and restoration. The separate
   [tracked loan](#tracking-the-inserted-value-through-one-loan) proves
   exact value identities.

**Scope.** The original proof checks the bodies and safe prototypes
of six safe clients. The [repeated exchange](#repeated-replacement-through-one-slot)
extends it with three more. The three private adapters `from_borrow`, `pass_child` and
`attach` have explicit, checked contracts. The driver checks the private
copies of both methods and all nine accessors. Setup audits the ordinary
comparison input and prints its implied bound. Neither proof enables
`-allow_assume`. The safe prototypes checked here belong to the view
clients. The ordinary public push prototype still needs the allocator
bound for the full receiver lifetime on expiring nonzero-sized storage.
The [by-value covariance](#by-value-covariance) obligation is also open.

Run `VF_VEC_JOBS=8 bash repros/covary.sh` from the proof directory.
The [driver](repros/covary.py) uses the same pinned tools and scalar
helper as the closed caller. Each refinement selects the eleven public
bodies and their eleven copies. The original measurements below precede
the added loop. The [current results](#repeated-replacement-through-one-slot)
include both branches.

| Mode | Statements | Proof | Refinement |
| --- | ---: | ---: | ---: |
| Abort | 805 | 22.0 s | 43.8 s |
| Unwind | 802 | 23.6 s | 42.4 s |

The WSL run on the shared checkout on 2026-12-21 took **125.3 s**
with **542,100 KiB** maximum child RSS.

The original driver compared all nine client MIR bodies with a second build using
only safe Rust and public calls, allowing the two private method names.
It also compared both method copies to the originals and checked the
targets' drop edges. With unwind enabled, normal implicit drops in the
original clients were confined to the `input`, `output` and `unused`
option locals. The expanded driver still checks local identities and
counts cleanup drops. See the [limits of implicit
drop checking](#destructor-unwind-coverage).

Rustc reports `Vec` and `RawVec` covariant in both parameters in each
build. The view is covariant in both lifetimes and invariant in `T` and
`A`. Rustc accepts the common lifetime and the positive `Send` witness.
It rejects extending either lifetime to `'static`, omitting either
`Send` bound (E0277) and popping while the slot is still needed (E0499).
No compiler diagnostic supplies a fact to VeriFast. In a separate
check the `Vec`, `RawVec` and `RawVecInner` declaration text matched
across the original, safe caller and both proof inputs. The diagnostic
checks also rejected changed variance for `T` and `'r`, a different
source file, a changed lifetime and a different compiler error code.

All 18 mutations kept the executable Rust tokens unchanged. The driver
requires the intended first error and the corresponding function with
unwind checking enabled. A replay of each diagnostic with the error
removed or the function changed failed the check.

| Mutations | Rejected claim or missing permission |
| --- | --- |
| `shorter_loan`, `shorter_access`, `shorten_body` | Both lifetime changes require proofs in the ownership rule and the client. |
| `send`, `send_back` | Changing the thread requires converting the protected contents in both directions. |
| `restore`, `release`, `no_label` | The inverse, original borrow and named loan must each be established. |
| `widen`, `long_slot` | Knowing the upper bound does not justify access for the entire parent lifetime. |
| `open_header`, `slot_alias` | Neither the named borrow nor the exclusive slot leaves the header free. |
| `access`, `issue` | The requested interval needs storage coverage and a full borrow of the element. |
| `no_outer`, `no_inner` | The result must fit in both input lifetimes. |
| `parent`, `cleanup` | Recovery needs the parent loan and the correct fraction of the child token. |

## Repeated replacement through one slot

This extends [the same command](#shortening-both-lifetimes-on-the-covariant-declarations).
The [loop](repros/repeat.rs) is generic in `T` and `A`. It moves the two
values, so it needs no copying, cloning, equality comparison or default
value. The [driver](repros/repeat.py) reuses the actual reference field,
ownership, shortening and transfer proofs from [Slot](repros/deferred.rs).

**What the caller gets.** Let `x` be the push input and `y` the first
replacement. The exact client always keeps the displaced value. Its
two result fields are called `original` and `popped` in `Returned`.

| Case | `original` | `popped` | First spare slot after return |
| --- | --- | --- | --- |
| Full at entry | `x` | `Some(y)` | No spare slot. Neither exchange nor pop runs. |
| Room, zero or positive even count | `y` | `Some(x)` | Bits of `x`, without another owner |
| Room, odd count | `x` | `Some(y)` | Bits of `y`, without another owner |

Both values come back with ownership. Length, allocator, buffer,
capacity, initialized prefix and the rest of the spare storage are
preserved. The cases also cover zero-sized elements. The argument
uses the symbolic count and the parity of `count - left`. At loop entry
`left == count`. The invariant records one owner in the typed cell and
one in the pending option. The nonzero guard justifies decrement.
The division and remainder lemmas show that a step reverses the two
roles. The proof uses no bound below `usize::MAX` or unrolling.

**The two checks use different contracts.**

* With closed borrows, `acquire` returns a `Slot` on success. A full
  borrow protects the element at the hidden storage lifetime. Each
  `change_value` uses its function lifetime, the allocator invariant
  and a temporary token trade to perform `mem::replace`. It returns
  the token before the optional explicit drop. `repeat_replace` calls
  it with `discard = false` on every iteration. The two safe prototypes
  reopen and restore both the outer handle and its nested element
  loan on either modeled exit. The `via_slot` branch in `exchange`
  keeps the result. `use_plain` ends the child before pop. The other
  branch retains the earlier direct reference proof.
* For exact values, the [round trip](round_trip.rs) supplies the loan
  of the slot, the hidden vector and the split ghost record. The safe
  `use_exact` client calls the checked private `update_slot` adapter,
  which names the reference lifetime when building the handle. Only
  the field and the opened typed cell are passed to the loop contract.
  The adapter requires the same storage inclusion as the original
  vector invariant. After the loop the caller updates the record,
  ends the loan, rebuilds the initialized prefix and calls pop.
  The pop unwind clause records the exact last value from the table
  before retiring that slot. Push unwind restores the initial state.

The Rust lifetimes on the local mutable handle borrow are inferred by
rustc. The functional contracts for the loop and the single exchange
use permissions to the field and element. They make no claim that the
local stack variable lives as long as the vector loan. The private
handle can cross a call boundary. Producing an unrestricted `&mut T`
for the full incoming lifetime from ordinary public push remains open.
A repeat of `bash repros/obligations.sh --small` took 2.861 s and
reproduced the [parent lifetime failures](#pinned-release-probes).

The two helpers separately support `discard = true`. On a destructor
panic, the postcondition retains the newly stored element, its ownership
and the slot address. The outside value is consumed. The two vector
callers choose `false`, so they keep both values. Their unwind proofs
cover the modeled method failures. Ordinary implicit drops in the
added helper bodies concern drained options. The driver checks their
local identities and the explicit `mem::drop` sites in rustc MIR.
The [implicit drop limitation](#destructor-unwind-coverage) still applies.

**Validation.** Run `VF_VEC_JOBS=8 bash repros/covary.sh` in this directory.
Each row checks both method copies and all nine copied accessors.
Each refinement checks all eleven public methods and their copies.
No run enables `-allow_assume`. The isolated run checks both helpers
and the Slot rules without an external specification or a skip flag.

| Crate | Mode | Statements | Proof | Refinement |
| --- | --- | ---: | ---: | ---: |
| Closed | Abort | 1,019 | 28.0 s | 51.6 s |
| Closed | Unwind | 1,016 | 26.1 s | 52.5 s |
| Exact | Abort | 741 | 23.9 s | 44.6 s |
| Exact | Unwind | 750 | 23.4 s | 44.1 s |

The final WSL run on the shared checkout on 2026-12-21 took **239.0 s**
with **541,752 KiB** maximum child RSS. It overlapped with a preliminary
run. The isolated proof checked 172 statements. All 49 negative proof
checks passed. The two crates share proofs, so their counts overlap.

The first crate matches twelve complete client bodies against safe
Rust using the public calls. The second matches four, including the
same two helpers. The only normalized calls are the private method
names. A separate comparison confirmed that both helpers have identical
source in both crates, panic modes and comparison inputs. In a separate
rustc check, a second change after the loop followed by pop compiled.
Moving pop before the loop or between the loop and that last change
failed with E0499.

The runner requires the first diagnostic and expected proof location.
The following 26 mutations change only annotations. Four change the
agreement between the stored value and its owner, so the failure
occurs in the corresponding safe prototype. The other failures are in
function bodies. The earlier 18 lifetime and transfer controls also run.

| Mutations | Rejected claim or missing permission |
| --- | --- |
| `no_capture`, `double_open`, `slot_recovery` | The handle needs the protected cell and must return the original loan exactly once. |
| `long_access`, `handle_alias`, `two_owners` | A local use cannot supply the full allocation bound, the header or an extra owner. |
| `no_coverage`, `keep_token`, `duplicate` | Each access needs storage coverage, repayment and exclusive access. |
| `unchanged`, `undo_on_drop`, `bad_parity`, `lost_current` | The safe prototype cannot restore a stored value with ownership of the other value. |
| `return_new`, `wrong_return`, `skip_iteration` | The returned value and iteration invariant must agree with the exchange. |
| `lost_owner`, `consumed_twice` | The pending value is owned until transferred or dropped. |
| `record_other`, `alias_header`, `close_cell`, `lost_end` | The tracked cell must agree with the record. Header recovery requires closing the cell and ending its lifetime. |
| `odd_pair`, `even_pair`, `spare_head`, `unwind_head` | Both returned values, the newly spare slot and the prefix at pop unwind depend on parity. |

Five additional mutations change executable Rust in isolated copies.
All five compiled. `wrong_drop` and `wrong_result` reverse the discard
decision. `too_early` stops with one exchange left. `underflow` subtracts
two. `discard_value` destroys the pending value in the loop and introduces
an unwind path that violates its contract. Each failure was required
to occur in the corresponding helper.

## Single-crate destructor client

Run `VF_VEC_JOBS=6 bash repros/pending.sh` in the proof directory after
setup. This separate check puts the caller, both target bodies, the
recovery lemma and a safe Rust `Drop` implementation in one crate. The
[client](repros/pending.rs) takes ownership of a vector and consumes both
inputs. The earlier [construction client](#construction-with-a-named-lifetime)
returns the answer to its caller. The destructor consumes the answer inside the crate.

**How ownership reaches cleanup.** The safe function `package` builds a
`Pending` value containing the same vector and `Some` of the exact inputs.
A generic `Inputs` field lets the pinned translator use structural ownership
and sharing. `owned` moves the package into `drop_job`, whose explicit
`mem::drop` call consumes the closed ownership predicate and permits
unwind. Separately, VeriFast checks the actual `Drop::drop` body and
requires its generated prototype to restore all field permissions.
The proof relies on Rust to call the destructor and drop the fields.

`Drop` takes the optional pair exactly once. With inputs present it calls
the safe round trip and explicitly drops the answer. In [the round trip](round_trip.rs),
the [driver](repros/pending.py) changes only annotations. It closes
ownership of the result at each return site and retains both equalities
for the original and replacement values. This makes the owned pair
available at the cleanup boundary. Trying to delay the conversion until
after the call left a dead cleanup block in the pinned translation.

| Exit from `Drop` | Proof before field destruction |
| --- | --- |
| Empty input | No operation on the vector. All spare slots are unchanged. |
| Normal return after processing | Input is `None`. Full capacity preserves all spare slots. Otherwise the first spare slot holds the bits of the popped replacement. |
| Unwind from push | Restore the whole header and the original spare slots. |
| Unwind from pop | Rejoin the header and retire the last slot. The vector cannot drop it again. The model still permits a leak of that element. |
| Unwind while dropping the answer | Reuse the whole vector from the successful return. The answer has already been handed to `mem::drop`. |

The destructor's prototype proof creates a Boolean ghost cell initialized
to false. The round trip sets it to true exactly on its two normal returns.
On an unwind with the cell still false the proof applies
[`recover`](repros/cleanup.rs) to the actual split postcondition. On every
exit it checks the original buffer, allocation identity, pointer, capacity,
length, initialized values and element ownership before closing the vector.
Only the bookkeeping cell is discarded at this step.

**Two receiver declarations.** The unindexed proof uses the public methods
in the fixed-parameter declaration with [conditional storage](#conditional-storage-support).
It retains the required fraction separately across the round trip. The
indexed version uses the named region in the vector type. Its unsafe
`construct` entry point starts with a thread token and an exclusive
`Some(Parts)` containing an owned RawVec, legal length, initialized prefix
with element ownership, spare range and both owned inputs. It chooses the
call lifetime for the index and needs no extra lifetime token or allocator
bound from the caller. `take` leaves `None` on both exits and `unwrap`
receives a known `Some`. The [assembly](repros/assemble.rs) contract
conservatively permits unwinding. Rust drops the replacement and then
the value on that edge. Both require element ownership.

**Checks on 2026-12-21.** The script ran from the shared checkout under
WSL. Both production snapshots matched byte for byte before staging.
The staging step prints the ordinary template's allocator assumption.
The driver replaces that template before verification and audits both
proof trees and every mutant for assumptions. Neither proof uses
`-allow_assume` or an external caller contract. The
unwind run uses the same checked scalar helper interface as the main suite.

| Mode | Statements | Proof time | Refinement time |
| --- | ---: | ---: | ---: |
| Abort | 1,582 | 82.2 s | 87.5 s |
| Unwind | 1,646 | 61.8 s | 92.2 s |

The two positive runs require body and prototype logs for both target
methods, the safe callers and both destructors. They check the assembly,
construction and recovery bodies too. Each destructor has two return
events with abort and five with unwind. `launch` has one and six,
`construct` one and two. The counts include modeled cleanup outcomes.

The refinement checker compares the two targets and the nine accessors
in the fixed-parameter declaration. It also checks the six Vec methods
in the indexed declaration against the corresponding production methods
inserted verbatim into that same impl. The log must show all 17 method
checks and both inlined scalar calls. These comparisons keep the type
declarations fixed. They do not prove that the two types are interchangeable.

In each panic mode the driver compares the unindexed destructor, packaging,
explicit drop helper, owning caller and round trip against their MIR compiled
with the production modules. It checks the corresponding indexed bodies
after normalizing paths, impl locations and the extra lifetime. It compares
the indexed and unindexed Vec methods on both sides, including the const
accessors' compile-time MIR. The driver requires the explicit drop and both
assembly cleanup drops in the relevant MIR.

The complete run took **414.7 s** with **540,936 KiB** maximum
child RSS and six workers. The commands ran alongside the lending suite.

All 19 mutations ran with unwind enabled. Two require rejection of
`on_unwind_ens false` in the two versions of `drop_job`. The script requires the first
proof error, the associated source line and the name of the body or
prototype being checked. Six failures concern the destructor prototypes,
including omitting recovery for either declaration, reversing the recovery
condition and withholding ownership at field destruction. Seven check the
pair, spare storage, status updates and slot retirement. These include two
Rust changes that swap the inputs. Four check construction. Claiming
`'static` fails the allocator inclusion and leaving `Some` on unwind
fails the option postcondition. Withholding ownership of either input
fails at `drop_in_place` for that value.

The original straight-line caller remains an [open call site](#construction-with-a-named-lifetime).
It lacks a place to restore the split permissions before rustc drops the
stack local. A fresh `bash repros/construct.sh` run alongside this check
took 204.662 s. It reproduced the missing RawVec field permission at
`x_addr` on unwind, the successful direct call with abort and the two-crate
proof with unwind enabled. The [small probes](#pinned-release-probes)
`lifetime.rs`, `variance.rs` and `bash repros/obligations.sh --small`
also reproduced the open lifetime and covariance obligations. Full Rust
aliasing semantics remain outside the proof.

## Returning both values in one crate

After setup, run `VF_VEC_JOBS=8 bash repros/returning.sh` from the Vec
proof directory. This [test](repros/returning.rs) combines construction,
the safe round trip, cleanup and return of the exact owned answer in one
Rust crate. Its two proof passes use the same [prototype](repros/route.rsspec).

**What the caller gets.** The safe function `owned` consumes an indexed
vector and two arbitrary owned values. On success it returns a record
whose first field equals the original value and whose second field equals
`Some(replacement)`. The caller owns both. On full capacity the round trip
recovers the rejected value without touching storage. Otherwise it replaces
the inserted item through the returned reference, ends the loan and pops
the replacement. The vector is dropped before either value escapes.

The unsafe entry point `scoped_use` accepts `&mut Option<Parts<RawVec<T, A>, T>>`.
Its precondition supplies `Some` with a valid owned buffer, legal length,
initialized prefix with element ownership, spare slots and both input values.
The only additional resource is the thread token. It takes the input once
and chooses the call lifetime as the allocator index. It returns `None`
in the input location on both exits. The local output starts as `None`,
so cleanup can run before the answer is available. The final `take` leaves
that output empty. Both option unwraps in this function have a known `Some`.

**Why two passes.** The ordinary functional postcondition of the round trip
keeps the pieces of the header separate on unwind. Rust can go directly
to the cleanup block before a caller annotation can reassemble them.
In the pinned implementation a function definition supplies its functional
contract to local callers even if there is also a prototype. The
[driver](repros/returning.py) checks the following two obligations in order
for each panic mode.

1. VeriFast verifies the body of `route` with the detailed functional
   contract derived from [`round_trip`](round_trip.rs). The prototype
   implementation proof must convert the input, call that checked body
   and deliver full ownership at the original address on both exits.
   On push or pop unwind it executes [`recover`](repros/cleanup.rs). Before
   handing the vector back it checks the buffer, length, allocation ID,
   base address, capacity, original initialized prefix and element ownership.
   The modeled pop unwind still permits leaking the retired element.
2. The caller pass presents the very same prototype to VeriFast, leaving
   `route` without inline specifications so that `-skip_specless_fns` uses
   the checked interface. It checks `execute`, `owned` and its generated
   safe prototype, `construct` and `scoped_use`. In the first pass only
   these four caller bodies lack their annotations. Both passes check the
   target bodies and safe prototypes in the fixed and indexed declarations,
   the nine accessors, both safe round trips and the adapter helpers.

**Type and ownership checks.** The external header uses a generic `V` and
a tuple of two `T` values. This avoids redeclaring local structs in a
separate header. Keeping `execute` generic lets the verifier free its
local storage as a single value after implicit drop. In a direct trial
with the nested header, the drop consumed the vector but freeing its
storage still required `struct_RawVecInner_padding`.

The only invocation of `execute` selects `V = indexed::Vec<'r, T, A>`.
The private unsafe adapter casts its raw pointer back to that same type.
The checked helper `recast` preserves the pointer and the order of the
two values. It moves both inputs at the call so there is no cleanup
branch for arguments left behind during a non-unwinding conversion.
Before dereferencing, the proof requires an exclusive typed points-to
permission and vector ownership. The predicate `ready` is defined in
the crate. It requires two proofs converting the owned header at any
address in opposite directions. The safe prototype and the assembly
proof both construct these as **identity conversions** on the exact
same type. The conversion proofs are used before and after the call.
Only the two logical witnesses are discarded. No general conversion
between different Rust types is claimed.

`unpack` handles both possible inputs, including dropping the original
if unwrapping `None` panics. The exact round trip proves it always passes
`Some`. This separates the unwrap proof from the cleanup of partially
moved results. Dead-code checking stays enabled.

| Modeled unwind | Cleanup checked by the caller |
| --- | --- |
| Assembly | Drop the pending replacement and original input. The assembly contract conservatively permits a panic. |
| Push or pop | The prototype restores the vector. Rust implicitly drops the local in `execute`. |
| Explicit vector drop after a normal round trip | Drop the pending popped value and the original. Neither is returned. |

**Validation on 2026-12-21.** Both snapshots matched the shared checkout
byte for byte. The driver checks the same external prototype before
each pass and compares the annotation-free source and the whole printed
MIR between passes. It also checks the relevant caller bodies against
MIR compiled with the production modules. The indexed projection is
compared with the unindexed methods in both versions. The driver checks
that `owned` passes the indexed vector type and that the unwind MIR
contains the three cleanup drops in `execute` and the two in `construct`.

| Mode | Implementation | Returning caller | Refinement |
| --- | ---: | ---: | ---: |
| Abort | 1,451 statements in 25.2 s | 1,468 statements in 25.3 s | 42.7 s |
| Unwind | 1,509 statements in 26.1 s | 1,526 statements in 24.0 s | 44.6 s |

The script took **161.9 s** with **542,396 KiB** maximum child RSS on
the shared checkout under WSL. Some subprocesses ran concurrently. The
statement counts overlap. A separate `-verbose 10` replay of all four
positive proofs reproduced the counts without the RawVec inconsistency
warning. Neither pass uses `-allow_assume`. The staging message about
the allocator assumption describes the initial template. The driver
replaces that version and audits every input crate before verification.

Each run checks body selection using `-verbose 1`. The implementation
requires one return event with abort and three with unwind for `route`.
For `execute`, `owned`, `construct` and `scoped_use` the caller pass checks
one each with abort and respectively seven, two, six and six with unwind.
These counts include modeled outcomes of destructor calls. The refinement
log must show both targets and nine accessors plus all six methods of the
indexed projection and both scalar helper calls. Each representation
remains fixed across its comparison.

The 18 isolated negative tests use unwind checking. Nine exercise the
implementation, including an incorrect result promise, a no-panic claim,
missing conversions or recovery, a wrong length and three swaps in Rust.
Nine exercise the caller. Removing ownership of the vector on unwind
fails at `drop_in_place`. Removing it on success fails at `mem::drop`.
Withholding either result fails when the vector drop itself unwinds.
Other tests omit the identity conversions, swap the returned values,
claim a static allocator lifetime or leave the input occupied on unwind.
Each test checks the first verification error, source excerpt and body
or prototype responsible. During development the runner rejected a
malformed comment in the assembly mutation. The corrected test fails at
the missing `is_transfer` proof in `assemble`.

Fresh `bash repros/obligations.sh` and `bash repros/variance_loans.sh`
runs took 68.6 s and 24.9 s. The former reproduced the allocator
lifetime, element size and length upcast diagnostics. The latter matched
the four safe callers' MIR in both panic modes and confirmed that rustc
rejects popping during a live slot loan and overlapping reborrows.

**Scope.** The two checks rely on the driver, rustc and VeriFast's
prototype compatibility rule. The checked adapter adds an unsafe
boundary to this test client. The original [direct call](repros/construct.rs)
remains a separate failing example. This result uses a named allocator
lifetime and does not settle covariance, the ordinary push prototype's
outlives requirement or full Rust reference semantics.

## Construction with a named lifetime

Run `bash repros/construct.sh` from the proof directory after setup.
The [client](repros/construct.rs) starts with the resources of an arbitrary
valid vector. Its entry point `scoped_use` requires a thread token, an owned
RawVec, a legal length, the initialized prefix with element ownership, the
spare slots and two owned input values. There is no lifetime input. It
temporarily trades part of the call token to name the allocator lifetime.
The test helpers have explicit unsafe interfaces.

**End to end with abort.** The helper `build` constructs the indexed value.
After `indexed_client::round_trip`, the caller checks the recovered buffer,
length, allocation ID, base address, capacity, initialized prefix and spare
slots. It closes ownership of both the vector and the pending pair. The
generic `finish` drops the vector and returns the pair. The caller opens the
pair to prove the exact original and replacement values and their ownership.

**Separately checked with unwind.** The [cleanup proof](repros/cleanup.rs)
takes the entire functional `on_unwind_ens` of the safe client, renaming
only the thread variable. The predicate `failed` also records the initial
length equality, nonnegative length and allocator lifetime bound. In the
temporary crate the safe prototype must produce that predicate on the
actual unwind path. The script checks that the functional contract and
executable client text remain unchanged.

* `recover` reassembles the header, restores the original length, buffer,
  allocation, capacity and owned prefix, and distinguishes both failures.
  On push unwind the spare slots are unchanged. On pop unwind the first
  spare slot retains the bits of the replacement. Its ownership has been
  retired, so the shortened vector cannot drop that element. This allows a leak.
* `cleanup` consumes that same predicate and calls
  [`drop_in_place`](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L597-L600)
  with complete vector ownership. On either exit it returns the thread
  token and storage for the header. The driver requires four return events
  across the two input cases and the two outcomes of destruction.
* `build` has no unwind edge. `finish` uses the pinned
  [`drop` contract](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L414-L418).
  The check includes implicit cleanup of the pending result if dropping
  the vector unwinds. Destructor implementations remain outside the proof.

**Open direct call site.** The last run adds the stack-local `construct` to the
successful unwind crate. On a panic from the round trip, rustc immediately
tries to drop `x`. The functional postcondition supplies split permissions
on its header. The next caller annotation runs only on normal return.
VeriFast reports a missing fraction of `points_to<raw_vec::RawVec<T, A>>`
for the local buffer field. The independent `cleanup` call proves the
resources suffice given an opportunity to apply `recover`. The compiler's
implicit drop has no such proof step here. The script requires this specific
failure in `indexed::construct`. It remains separate from the main suite.

Run `bash repros/construct.sh --small` for the
[30-line example](repros/implicit_drop.rs) alone. It uses no Vec code,
external spec, assumption flag or function filtering. The same Rust code
passes with unwind enabled when the inner function keeps the whole header
ownership closed (46 statements). Opening it around the call passes with
abort (51 statements). On unwind, implicit drop requires `Header<T>`
ownership before the caller can close it. The failure concerns ownership
alone. The full example also has split field permissions to recover.

### Implicit drop across two crates

The full `bash repros/construct.sh` run checks two further callers under
`panic=unwind`. One constructs a local indexed vector. The other is a safe
function taking a vector by value. Both call the same safe round trip
via a small [wrapper](repros/through.rs). Neither target changes.

**How the proof crosses the call.** The [driver](repros/modular.py) copies
the successful cleanup crate. In this copy it makes `RawVec` and the
`raw_vec`, `indexed`, `indexed_client` and `returned` modules public so the
second crate can use their types. It appends an [assembly helper](repros/assemble.rs)
and a wrapper that puts the pair in `Answer<T>`. The function
`answer(value, replacement)` is defined by a record with fields
`original = value` and `popped = Some(replacement)` inside that pair.
The wrapper keeps the functional contract of `round_trip` with that extra
field on the result. Three lemmas used in its safe prototype justify the
contract exported to the next crate.

| Lemma | Input | Checked output |
| --- | --- | --- |
| `enter` | Whole header, owned vector, both input values and thread token | Functional precondition plus the initial length and allocator facts |
| `success` | Successful functional result and allocator fact | Complete vector, owned answer and exact answer equality |
| `failure` | The split unwind result and initial facts | Whole header, complete vector ownership and thread token via `recover` |

The provider run checks the bodies and prototypes of the indexed methods,
round trip and wrapper, and the assembly and lemma bodies. Only after it
succeeds does the driver create `provider.rsspec`. It copies the precondition
of `enter` and the postconditions of `success` and `failure`, adjusting
names and module paths. It copies the constructor contract and exports
opaque types, a predicate for the input parts and the answer function
signature. It compiles the provider with rustc and supplies its metadata
and this specification to the [consumer](repros/consumer.rs). The consumer
runs without `-skip_specless_fns`, `-allow_assume` or `-ignore_unwind_paths`.

**What the caller must do.** The safe function `owned` starts with
a vector. The unsafe `construct` starts with an input record containing
the buffer, length and two values. Its `parts` predicate requires a valid
owned RawVec, initialized range, element ownership, spare range and
length bound. It also requires the allocator lifetime inclusion. The
assembly contract conservatively permits unwinding, so this caller must
also account for the two values if assembly fails. The separate `build`
proof checks the absence of an unwind in the struct construction itself.

Both callers keep the returned answer in a local until `mem::drop(x)`
returns. If the round trip panics, rustc drops `x` immediately. If dropping
`x` panics, rustc drops the pending answer. The script checks both cleanup
drops in each caller's printed MIR. It also requires five VeriFast return
events for `owned` and nine for `construct`. These counts include the
pinned model's outcomes for destructor calls. They do not measure distinct
runtime panic scenarios.

The calls pass `'r` for both ghost lifetime arguments of `through`. The
first region is absent from the exported assertions and conveys no claim
about how long the reference lives. Rust infers the short reborrow
independently. The second region identifies the indexed type.

The unsafe `scoped_use` entry point requires no named lifetime or extra
allocator token. It uses its function lifetime as the index. The caller
provides separate input and output storage. `move_out` uses `ptr::read`
to transfer the input record once. Only normal return writes the owned
answer with `ptr::write`. Both exits return permissions for the storage.
This entry point has a different storage interface from the direct caller.
It lets the proof introduce the region before moving any inputs and
release it after handing off the result.

**Trust boundary.** VeriFast checks the provider and consumer separately.
The driver and rustc are trusted to match declarations, module paths,
the order of type and lifetime arguments and the opaque interpretations.
VeriFast checks no cross-crate certificate here. The imported assertions
come from verified code and lemmas outside the production refinement
matrix. This construction uses the
temporary indexed declaration and the same pinned drop contracts as the
single-crate check. It leaves the original direct call's diagnostic,
the production variance problem and the ordinary push bound open.

### Construction check measurements

The supplemental script exited 0 in 223.2 s with 330,328 KiB maximum
child RSS under WSL on the Windows checkout. This includes the small
example and the expected failures. Statement counts for different
configurations overlap. The consumer is a separate crate.

| Check | Result | Time |
| --- | --- | ---: |
| Direct caller with abort | 1,492 statements verified | 27.7 s |
| Rust receiver bounds | `'r: 'a`, `A: 'r` and `A: 'a` accepted | 3.2 s |
| Replace `&'r A` with `&'r ()` in the marker | E0309 at `A: 'r` | 2.5 s |
| Helpers and safe prototype with unwind | 1,514 statements verified | 28.8 s |
| Provider with unwind | 1,561 statements verified | 30.1 s |
| Provider metadata and consumer MIR | Both compiled, cleanup drops present | 2.4 s and 0.1 s |
| Consumer with unwind | 80 statements verified, including `owned` prototype check | 0.3 s |
| Remove vector ownership on unwind | Implicit drop of the vector in `owned` fails | 0.2 s |
| Remove vector ownership on return | Explicit drop in `owned` fails | 0.2 s |
| Remove answer ownership | Implicit drop of the pending result in `owned` fails | 0.3 s |
| Swap original and replacement | Answer equality fails | 0.2 s |
| Remove the allocator inclusion from `construct` | Cannot prove the bound required by `assemble` | 0.2 s |
| Omit recovery in the provider | Missing whole vector permission in `failure` | 25.1 s |
| Remove push header restoration | Missing RawVec field permission in `recover` | 24.9 s |
| Remove pop retirement | Missing `array_at_lft` for the old prefix in `recover` | 26.5 s |
| Claim unchanged spare after pop unwind | Cannot equate the updated spare list to `spare` in `recover` | 25.3 s |
| Direct caller with unwind | Missing local field permission at implicit drop | 23.9 s |

## Direct calls with cleanup

Run `VF_VEC_JOBS=8 bash repros/direct_drop.sh` from the Vec proof
directory after setup. The [new caller](repros/direct_drop.rs) takes an
owned RawVec with an arbitrary initialized prefix, spare storage and two
owned values. The proof uses the same [parts predicate](repros/assemble.rs)
as the earlier construction check.

### What the call guarantees

In a temporary crate the [driver](repros/direct_drop.py) places the
[three checked lemmas](repros/through.rs) in the `safety_proof` of
`round_trip` itself. The safe caller in that crate still checks the
full and spare cases against the public methods. With space available
it replaces the pushed element through the returned reference, recovers
the unique vector and pops the replacement. With no space it retains
the rejected input and the unused replacement.

* `enter` opens the owner and exposes the original state. On the indexed
  declaration it retains the allocator bound. On the unindexed declaration
  it retains the [storage support](#conditional-storage-support) from the owner.
* `success` checks the buffer, length, allocation, prefix and spare range
  from the functional postcondition. It closes the two owners for the
  vector and the answer. The exported answer is exactly the original
  input paired with `Some(replacement)`.
* `failure` invokes [recovery](repros/cleanup.rs) before the caller can
  reach cleanup. After a push failure the old spare range is preserved.
  After the modeled pop unwind the first spare slot records the replacement
  without giving the caller a second owner. Both exits restore the old
  length, buffer and prefix with its element ownership.
* `unpack` consumes an owned answer and the equality identifying its
  contents to produce the two individual owners. It opens the transparent
  field, the pair and the option. The two `release` proofs in the calling
  crate use this rule twice and retain ownership of the returned vector.

The external contract exposes whole ownership, the two header equalities
and the exact answer on success. The detailed array assertions stay in
the provider. The driver extracts the interface from each successfully
checked provider, compares the abort and unwind imports, and builds the
caller against rustc metadata. The provider uses `-skip_specless_fns`.
The driver checks body execution and prototype checks for both sets of
six Vec methods, the five RawVec accessors and the two safe round trips.
The caller uses no skip option. The ordinary assumption reported during
shared template preparation occurs in neither verified crate. None of
the four proofs permits `-allow_assume`.

### Rust callers and cleanup

The driver compares the executable statements of `build` and `construct`
with [the earlier helpers](repros/cleanup.rs) and [caller](repros/construct.rs)
after removing comments. The new `build` contract allows a conservative
unwind, so the caller also checks cleanup of the two unconsumed inputs.
`construct` calls `round_trip` directly with a local mutable reborrow.
The exported assertions are independent of its short lifetime. Only the
second lifetime argument identifies the indexed type. No pointer cast,
intermediate Rust call or private routing function occurs between
construction and the round trip. The original generic `finish` drops
the vector and checks cleanup of the pending answer if that drop panics.

`scoped_use` takes the four inputs by value. It moves them in one local
record through `Option::take`, uses its function lifetime as the allocator
index and returns the owned answer. The two local options keep empty
storage available for cleanup. Destructuring the input record before
the call generated unused cleanup blocks for the individual locals.
Moving the fields at the call kept dead-code checking enabled.

The safe clients `twice` and `twice_plain` each call the same operation
twice on one vector. The first call must restore enough permission for
the second. Both clients prove unchanged buffer and length, the exact
two answers and ownership of all three returned fields. The driver
compares their printed MIR after normalizing names and the erased
index. It requires the cleanup drops for `x`, the first answer and the
two remaining inputs. In unwind mode VeriFast logged 13 return events
per safe client, eight for `construct`, three for `finish` and twelve for
`scoped_use`. These count verifier paths including destructor outcomes.

### Representation and limits

Three probes isolate why this test uses a transparent `Answer<T>`
around `Returned<T, Option<T>>`. A Rust source annotation referring to
`std::option::Option` passes. A sibling external specification declaring
a predicate on the same type reports `No such inductive type, class,
or interface`. The pinned [header parser](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_translator/vf_mir_translator.ml#L402)
lists only the prelude as a dependency of each header. A public
`Option<T>` field directly in the answer fails generation of its default
`.share` predicate. The transparent wrapper retains the generic fields
of the original pair. It changes the test client's return type and the
two result expressions. Neither target needs this wrapper.

VeriFast checks each crate separately. Matching the imported declarations
and the checked export lemmas still depends on the driver and rustc.
The unindexed provider uses conditional storage support. The indexed one
uses a named allocator lifetime. Both use the fixed-parameter harness.
The original single-crate client with split unwind permissions still
fails at implicit drop. This experiment leaves covariance, the ordinary
push prototype's missing outlives fact and full Rust aliasing open.

### Results and controls

On 2026-12-21 the shared-checkout WSL run took **96.4 s** with
**612,988 KiB** maximum child RSS. Refinements ran concurrently with the
proofs. Four additional Linux runs at `-verbose 10` reproduced the counts
without inconsistency warnings.

| Mode | Provider | Caller | Refinement |
| --- | ---: | ---: | ---: |
| Abort | 1,441 statements in 26.9 s | 127 in 0.3 s | 46.2 s |
| Unwind | 1,475 statements in 25.6 s | 128 in 0.3 s | 45.1 s |

Both snapshots matched production byte for byte. The two round trips and
`build` had the same MIR when compiled against the production bodies.
Both refinements checked the targets, nine accessors, six indexed methods
and two scalar helper calls. The temporary RawVec visibility and parameter
marker are identical on the two sides. The initial comparison caught a
visibility change applied to only one side.

All 19 isolated mutations were rejected under unwind checking. The
driver requires the first diagnostic, its assertion and the relevant
function to agree.

| Mutations | Checked failure |
| --- | --- |
| 5 provider changes | Missing recovery, missing option opening, lost storage support, wrong spare contents or reversed result |
| 4 vector ownership changes | Failure at `finish`, the next borrow or the implicit `drop_in_place` on unwind |
| 4 header changes | Each repeated caller needs both buffer and length preservation |
| 2 answer ownership changes | Failure at `finish` or when dropping the first answer during the second call's cleanup |
| 4 caller changes | Swapped construction inputs, a static allocator claim, reversed second call or missing transfer of its owners |

A fresh `bash repros/construct.sh` run on the same checkout took 207.5 s
and reproduced the original failure. The direct caller passed in abort
mode. With unwind enabled, VeriFast required a fractional `points_to`
permission for the RawVec field of `x` during the implicit drop. The
original test still requires that exact failure.

## Scoped storage on an existing vector

Run `bash repros/storage.sh` in this directory after setup. The scope is a
push, replacement and pop, with the full-vector branch returning the two
inputs. Both public methods also pass their individual prototype checks
for the direct storage interpretation. These checks use the same fixed
RawVec parameters as the main public proofs. They add no lifetime index
to the vector and require no allocator token in its ownership.

The [driver](repros/storage.py) takes the exact right-hand side of the main
`Vec.own` for `ordinary`. The provider's separate type interpretation uses
`array`, `array_` and `points_to` from `prelude_core.rsspec`. It retains the
same header, allocator, allocation identity, prefix ownership and optional
spare values. On pop, `aligned_offset` uses the length of the prefix before
the last element to derive alignment from the base and layout. The direct
slot has everything needed for `close_full_borrow_content`. The inverse
opens the slot with the future value and reassembles the vector.

The [conversion lemmas](repros/storage.rs) change the prefix to optional
values, join the two ranges and call `open_array_at_lft_` once. The closing
token records the base and capacity. `release` accepts any valid new split
and contents over the same buffer. Both directions prove the lists agree
exactly. Ownership of each initialized element is tracked separately.

The [adapter](repros/storage_adapter.rs) wraps the result as in the
construction check. The driver inserts the three functional clauses of the
checked `through` function into the following proofs.

| Proof | Resource transfer |
| --- | --- |
| `enter` | Uses half the caller's function token and its inclusion in the type lifetime of `A`. `Vec_inv` gives inclusion in the allocation lifetime. Keeps both closing tokens outside the call. |
| `success` | Restores ordinary storage and the caller's token. Checks the answer, original prefix and exact spare list, including the replacement bits when push succeeded. |
| `failure` | Restores the split header. After a pop unwind it retires the last element and proves the changed spare bits. Both paths restore ordinary storage and the caller's token. |

Only after the provider passes does the driver export the external sides of
these proofs. The [caller](repros/storage_client.rs) imports `ordinary` as
an opaque predicate distinct from the direct `Vec.own`. The safe function
`run` takes a local `Access` view whose ownership is just a full borrow of
the header and ordinary resources. Its marker keeps this view local to the
thread. The proof checks lifetime shortening and closes the loan on both
exits. The function body must repay its function token even on unwind.
`borrowed` and `again` take `&mut Vec<T, A>` with explicit unsafe contracts.
The latter calls the former twice and retains the first answer across the
second call. The driver checks two calls and the normal and cleanup drops of the
first answer in MIR. The caller runs without `-skip_specless_fns`.

This proves scoped use. The outer proof needs the allocation back before
its function token can be repaid. It cannot provide an ordinary caller
with a slot escaping that scope. There is no cast of an existing reference
or equivalence claim between the two ownership predicates. The correspondence
between checked clauses across crates relies on the driver and rustc.

The supplemental run on the Windows checkout under WSL took
**200.3 s** with **328,920 KiB** maximum child RSS. Both snapshots matched.
Erasing ghost code left the same Vec source as the main fixed-parameter
proof. In each panic mode the eleven selected methods had identical runtime
MIR across these two proofs. The const accessors also had identical
const-evaluation MIR. The ordinary assumption is present only in the
comparison input. Neither new provider uses `-allow_assume`. The unwind
provider imports the checked scalar helper. This diagnostic is outside
the six refinement runs and adds nine checks beyond the 55 main mutations.

| Check | Result | Time |
| --- | --- | ---: |
| Direct storage with abort | 925 statements verified | 24.7 s |
| Direct storage with unwind | 989 statements verified | 25.4 s |
| Caller with unwind | 71 statements verified | 0.3 s |
| Withhold the call token on unwind | Missing `lifetime_token(func_lft)` in `run` | 0.2 s |
| Withhold storage on either exit | Missing `ordinary` in each postcondition of `run` | 0.3 s and 0.2 s |
| Exchange the two answer values | Wrong result equality in `run` | 0.2 s |
| Omit the token trade back | Missing half token in `release` | 26.2 s |
| Skip retirement on pop unwind | Missing initialized prefix in `failure` | 25.0 s |
| Claim stale spare bits on pop unwind | Updated list cannot equal `spare` | 28.2 s |
| Exclude a ZST pop from maximum length | False assertion at `Some(last)` | 27.0 s |
| Exclude a ZST push to maximum length | False assertion at `Ok` | 26.6 s |

## Returning the protected slot

From the proof directory, run `bash repros/deferred.sh` and
`bash repros/deferred_refine.sh` after setup. These supplemental checks
keep the main suite unchanged. All new VeriFast passes run without
`-allow_assume`. The staging log also identifies the ordinary assumption
in the standard comparison tree, which is outside these passes.

### Contract and clients

The [driver](repros/deferred.py) generates two private copies of the push
body with the original `Result<&mut T, T>` return type. The first retains
the original functional contract. The second, `deferred_push`, also takes
the closing token for an opened receiver borrow at `k`. On `Err` it closes
the unchanged receiver and returns the input. On unwind the caller receives
the closing token and the same split header as in the main functional proof.

On success `defer_slot` checks the restoration proof from `lend_slot` up
to the conversion to an ordinary reference. It returns the lifetime token
and `full_borrow(k, full_borrow_content_at_lft(storage, t, ptr))` for the
exact address `base + len`. The `delayed` predicate pairs this loan with
`lifetime_inclusion(lft_of_type::<A>(), storage)`, derived from `Vec_inv`.
The header, prefix and remaining spare slots are inaccessible until the
borrow ends. The inverse accepts arbitrary later contents. The return
contract does not require `k` to outlive or be included in the allocator
lifetime.

The [five clients](repros/deferred.rs) have checked safe prototypes.

* `reuse` matches the bare reference returned by the private copy. Its
  child lifetime `k` comes from the same reborrow proof as `safe_reborrow`.
  The intersection of `k` and `func_lft` is included in both. The consumer
  knows `func_lft` is included in the type lifetime of `A`. This suffices
  for `full_borrow_at_lft_to_full_borrow` at the intersection. After
  `mem::replace`, the proof closes the slot, recovers both token fractions,
  ends the child and opens the parent for pop. The full borrow hides the
  identities of its contents. The separate exact round trip still checks
  those identities. On the full branch the unused replacement comes back
  without a pop.
* `acquire` gives the caller a `Slot<'a, T, A>` whose private reference
  field is exactly the inserted address. A function-type marker keeps `A`
  invariant. A second marker exposes the `Send` dependency on `T` to the
  front end. `Slot_send` changes element ownership under the full borrow
  in both directions. It needs `T: Send` and leaves the allocator behind.
  `Slot_own_mono` permits shortening the lifetime of the handle.
* `issue<'a: 'k, 'k, T, A>` takes the same receiver and input as `acquire`
  plus a private `Permit<'k, A>`. Its ownership records just
  `lifetime_inclusion('k, lft_of_type::<A>())`. The marker is invariant
  in `A` and `Permit_own_mono` proves that the region may shrink. The
  wrapper's safe prototype opens the witness and uses `'a: 'k`. On
  success the body shortens the protected borrow to `'k` and proves
  that storage covers `'k` by transitivity. The result gives the caller
  `full_borrow('k, <T>.full_borrow_content(t, p + n))`. The prototype
  uses `close_ref_mut_own` to deliver an ordinary `Result<&'k mut T, T>`.
  Failure returns the exact owned input. The unwind proof restores the
  receiver using the same cleanup contract as `acquire`.
* `receive` starts with the original receiver and two owned elements.
  It sets `'k` to `func_lft` with `let_lft`. VeriFast puts that lifetime
  inside both `'a` and the type lifetime of `A`. This proves the witness
  at its construction site. The caller uses the returned reference
  directly for `mem::replace`. It closes the slot with the replacement
  and leaves restoration to the original lender. Failure returns both
  inputs. The witness stores no token and the caller repays the entire
  function lifetime token on both exits.
* `resume_loan` lends the receiver to `receive` for the intersection
  of the parent lifetime and a fresh local lifetime. It keeps half of
  the available child token for `let_lft` and opens the receiver with
  the other half. The child ends after the call. A full vector returns
  both inputs immediately. After a successful insertion the lender
  reopens the parent and calls `pop`. A push unwind needs both child
  fractions to restore the parent. A pop unwind must instead restore
  the shortened vector and drop the pending result of `receive`.

Both `receive` and `resume_loan` move inputs and results across their
ghost scopes using `ManuallyDrop`. In each function two `ptr::read`
calls each move one initialized value exactly once. The wrappers are
never read again. This avoids unreachable drop blocks on the ghost
scope boundaries with unwind
enabled. No dead-code check is disabled. The driver checks that the
witness is zero-sized in MIR, that the result of `issue` is an ordinary
reference on success, and that the cleanup drops are the replacement
in `receive` and the response in `resume_loan`. These wrappers occur
only in the test clients.

The fixed-parameter variant starts with an ordinary `&mut Vec<T, A>`.
On the original covariant declarations the safe clients take a `Loan` by
value. In this variant `Loan.own` contains only the full borrow of the
ordinary header and storage. `from_borrow` checks construction from that
resource. The projection removes the main proof's witness and both
inclusions. Both variants check the slot in the same crate. The only
local contract imported on unwind is the checked scalar helper.

Passing a `Loan` value directly to `receive` at a block-local `let_lft`
region led to `Unbound variable ''b_typeid'` at the reference field on
the pinned verifier. The covariant version names the lifetime on
`pass_child`, which takes the reference, constructs the view and calls
`receive`. The driver copies the latter's functional precondition and
both exits, checks the adapter body and verifies its caller. The adapter
is private and has no trusted specification.

### Exact values through the same calls

The standard full borrow hides the slot value and the parent contents.
The [second proof](repros/deferred_exact.py) keeps those values visible
in separate functional contracts. It generates private copies of the
forwarders and a safe `exact_resume_loan` from the staged clients.
VeriFast checks both the safe prototype and body of this outer function.
The intermediate copies have explicit preconditions and checked bodies.
The first proof checks the safe prototypes of `acquire`, `issue` and
`receive`. The covariant adapter is private and unsafe in both proofs.
The driver compares rustc MIR function by function, including this
adapter, against the clients compiled with public Vec calls. It normalizes the generated function and method names.

1. `exact_acquire` and `exact_issue` forward the push value contract.
   On success the prefix ends before the new slot. The slot permission
   is separate from the spare tail and identifies the input at `p + n`.
2. `exact_receive` reuses the [round trip](round_trip.rs) split and
   ghost cell. The slot is opened for replacement while the rest of the
   vector stays borrowed. After the loan ends, the vector contains
   `append(xs, [replacement])` and the returned value equals `value`.
3. `exact_resume_loan` checks the pop against that exact sequence.
   It proves `result.original == value` and
   `result.popped == Option::Some(replacement)` on both normal paths.
   For a full vector the second field holds the unused replacement.
   Otherwise it holds the popped value. The original buffer, allocator,
   length, initialized prefix and its ownership are preserved. Only
   the first spare slot can change, and only on success.

### Scope of the lifetime result

The return lifetime `'k` can equal `'a` when the caller provides a
witness for the entire borrow. The concrete consumer derives a witness
only for its own call. The public method takes no such argument, and the
pinned front end still does not derive `A: 'a` from an arbitrary incoming
`&'a mut Vec<T, A>`. Its prototype is checked separately in the main
suite. The covariance and reference-model limitations remain.

### Results and controls

Before extracting the shared view and slot inverse, the
[proof script](repros/deferred.sh) took 177.4 s with peak child RSS
333,148 KiB. The [refinement script](repros/deferred_refine.sh) took
93.1 s with peak child RSS 542,020 KiB. These are wall times from
overlapping WSL runs on the shared checkout. The proof run used
`VF_VEC_JOBS=6` for the mutations. The default is two workers.
After the extraction I repeated the two scripts on the shared checkout.
The proof took 396.5 s with the default two workers. The refinements
took 90.5 s. These timings include concurrent work on the main suite.
The generated view and slot inverse matched the previous versions.
The table reports VeriFast statements. Each cell also passed its own
refinement and MIR comparisons.

| Receiver | Abort | Unwind |
| --- | ---: | ---: |
| Fixed parameters, ordinary ownership | 1,420 | 1,543 |
| Borrowed view, covariant declarations | 1,139 | 1,194 |

The driver requires verbose verification events for both push contracts,
pop, the nine accessors, the loan inverse, the five safe clients, the
additional functional copies and their safe caller, the type lemmas and
the separate round trip. It compares both push bodies
with the public method in rustc MIR and recompiles the clients with
public calls. The comparison normalizes private method names. Each
refinement checks the public targets, accessors and generated method
copies against their counterparts generated from production. The two
production snapshots matched the checkout byte for byte.

Seventeen independent mutations of the covariant unwind proof failed at the
expected obligations. The script checks the first error, the function
being verified and the annotated source location.

| Change | Observed failure |
| --- | --- |
| Convert for all of `'a` before shortening in `issue` | Cannot prove `lifetime_inclusion(lft_of('a_typeid), storage)` |
| Omit the witness in the safe prototype of `issue` | Cannot prove `A: 'k` at `call()` |
| Construct the witness for the whole incoming borrow in `receive` | Cannot prove `A: 'a` at construction |
| Return the protected loan without conversion | Missing ordinary full borrow at `'k` in the postcondition |
| Open the returned reference a second time | Missing full borrow at `func_lft` |
| Reopen the parent before replacement | Missing `full_borrow` of the receiver |
| Omit recovery of the intersection tokens | Missing child lifetime token at `end_child` |
| Open the entire child token without reserving half | Missing fraction at the lender's functional precondition |
| Omit the reserved fraction on push unwind | Missing child token at `end_child` in the lender's prototype |
| Skip child recovery in `resume_loan` | Missing parent token at return |
| Withhold ownership of the response before pop | Implicit drop needs the pending pair on unwind |
| Swap the two input arguments | Cannot establish `result.original == value` |
| Return `None` in place of pop | Missing vector at the original length |
| Omit the ghost cell update | Cannot close the slot with the replacement |
| Claim the original input after replacement | Recovered cell disagrees with `value` |
| Claim the vector header after lending the slot | Missing vector points-to permission |
| Remove `Send::send` | Missing element ownership on the destination thread |

The [rustc controls](repros/deferred_traits.rs) passed for handle
shortening, `T: Send` with arbitrary `A` and a return with `'k = 'a`.
Using the fixed declaration and public calls, rustc rejected seven
mutations. These extend the handle or the result lifetime, change the
allocator on the handle or witness, omit `T: Send` (E0277), or pop before
a later use of the handle or ordinary reference (E0499).

## By-value covariance

From the proof directory, run `VF_VEC_JOBS=8 bash repros/transport.sh` after setup.
This separate check uses the covariant type declarations and both private
method copies. Neither target depends on these diagnostics. Both positive
runs check nine conditional lemmas, allocator lending and two Rust
coercions, with no `-allow_assume` or `-focus`. The abort run also checks
the composed clients and a safe caller. With unwind enabled, a second
crate checks a safe caller that protects the temporary header before
entering the round trip.

### Shortening a borrowed allocator

[`shorten`](repros/shorten.rs) takes a `Vec<T, &'b A>` by value and returns
a `Vec<T, &'a A>` when `'b: 'a`. Its entire Rust body is `v`. The proof checks
the actual result against the unchanged pointer, capacity field, allocator
reference and length. It preserves the allocation ID. The contract asks
for the region inclusion and the persistent `Allocator_share` at `'b`
for exactly that allocator and ID. The pinned
[`Allocator_share_mono` and `close_Allocator_ref`](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L1147-L1170)
shorten the share and supply the allocator resource at `'a`. The original
allocator reference resource goes back to the caller. The proof never
copies the allocation block or the elements. The [allocator prelude](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L1104-L1170)
provides the direction from a share to a reference allocator. The converse
needed to obtain that share from an opaque `Allocator::<&'b A>` alone
remains open.

Neither caller supplies a type interpretation. The shared lemma
`shorten_header` obtains `type_interp::<A>` locally for `Allocator_share_mono`
and discards it afterwards. The [built-in rule](https://github.com/verifast/verifast/blob/26.10/src/verifast.ml#L783-L801)
restricts `produce_type_interp` to real functions and lemmas marked
`nonghost_callers_only`. This follows the
[LinkedList example](https://github.com/verifast/verifast/blob/26.10/tests/rust/safe_abstraction/linked_list/verified/linked_list.rs#L1709-L1713).
No type interpretation rule depends on this command.

[`shorten_round_trip`](repros/shorten_round_trip.rs) keeps the entire
initialized prefix, its ownership and the spare storage across that call.
It takes a mutable borrow of the shortened vector and calls the checked
functional copy of `round_trip`. The full branch returns the original input
and the unused replacement. The other branch replaces the inserted value
through the loan, pops the replacement and recovers the original length,
buffer, prefix and ownership. Only the first spare slot's bits can change.
These test functions have explicit unsafe interfaces. They exercise a
particular family of coercions for arbitrary `T` and allocator `A`.
The composed client's unwind cleanup is outside this check.

### Borrowing from an existing vector

The second proof derives the share at its source. In
[`existing`](repros/lend_vec.rs), the inputs are the ordinary functional
permissions for an existing `Vec<T, A>`, a thread token and ownership of
the two inputs. The caller supplies no allocator share, additional
lifetime bound, type interpretation or lifetime token.

1. [`scoped_raw`](repros/lend_raw.rs) opens the original buffer and lends
   `&mut buf.inner.alloc`. [`scoped_buffer`](repros/lend_call.rs) creates
   two nested lifetimes. The longer one, `'b`, is the intersection of
   the function lifetime with a local lifetime. The shorter one, `'a`,
   intersects `'b` with a second local lifetime.
2. `lend_raw` borrows the actual allocator field for `'b` and keeps the
   corresponding end token. The [allocator prelude](https://github.com/verifast/verifast/blob/26.10/bin/rust/std/lib.rsspec#L1104-L1170)
   supplies the sharing and reference initialization rules for `&*owner`.
   The buffer moves into a `RawVec<T, &'b A>`. The client cannot access
   the owner's field while the loan is active.
3. `lend_short` builds a `Vec<T, &'b A>` and returns it as `Vec<T, &'a A>`
   using the same `shorten_header` proof. The initialized prefix, element
   ownership and spare storage pass through unchanged. Both `lend_raw` and
   `lend_short` verify in both modes with `on_unwind_ens false`.
4. With abort, `lend_round_trip` uses the shortened vector through
   the [field client](#returning-a-slot-through-the-borrowed-allocator). The caller
   moves its temporary header into `ManuallyDrop::new` before ending
   either lifetime. It opens the header and discards the two shared
   reference allocator handles. It keeps all storage permissions. After
   both lifetimes end, `recover_allocator` consumes the original end token
   and proof that `'b` is dead to recover the owner at the original address.
   Ending `'a` alone is insufficient.
5. The proof rebuilds the caller's vector with the same allocation ID,
   pointer, capacity field, length, prefix values and element ownership.
   The allocator borrow hides the logical value of `A`, so this client
   proves recovery of the allocator resource for the same ID without
   asserting equality of allocator values. On success the first spare
   slot contains the bits of the popped replacement. With a full vector
   all spare storage is unchanged. The caller owns both returned values
   in either case.

The [safe caller](repros/lend_view.rs) opens and restores `Loan` around
`existing` and returns the original input and `Some(replacement)`.
VeriFast checks its prototype with the usual `Loan` lifetime condition
for nonzero-sized elements. This result is specific to the borrowed
view. It does not derive general `Vec_own_mono`.

This single-crate client runs only with `panic=abort`. An unwind before the
temporary header reaches `ManuallyDrop` could drop the buffer while the
original header still exists. The test code stays outside the library.
The [pinned translator](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_translator/vf_mir_translator.ml#L2592-L2598)
models `ManuallyDrop::new` as identity. The script checks its presence
and the absence of a drop in `scoped_buffer`'s MIR. A second build
redirects `shorten_round_trip` to the safe round trip and the field
client to public push and pop. The script compares the MIR of all
eleven affected clients and helpers, normalizing the callee names.

### Returning a slot through the borrowed allocator

The [`Field` view](repros/field.rs) contains `&'s mut Vec<T, &'r A>`.
Here `'r` is the actual lifetime of a reference to the original allocator
field. The mutable reference fixes the element and allocator types,
including `'r`. A zero-sized marker keeps the view local to the thread.
`Field_own_mono` proves that the receiver lifetime `'s` can shrink.
Its full borrow covers the temporary header, the ordinary vector
resources, the initialized owners and the spare array. It also records
the pure fact `lifetime_inclusion('r, id.lft)`. Neither a fraction of
the allocation token nor a separate lifetime index occurs in this view.

The proof of `field_insert` combines two facts.

* The lender **proves** the storage relation before transferring the
  buffer. In abort mode `scoped_buffer` chooses the shorter lifetime
  inside the call, which fits inside the lifetime of `A`. With unwind
  enabled `scope` chooses its function lifetime. `lend` uses `Vec_inv`
  on the original vector to complete the inclusion in `id.lft`.
* The explicit Rust bound `'r: 's` gives the safety proof the other
  inclusion. Deleting the bound still compiles, but VeriFast 26.10
  then fails to establish `lifetime_inclusion('s, 'r)`. The proof
  does not need to turn `'r` into `lft_of_type::<&'r A>()`.

The [driver](repros/field.py) copies the full functional contract
from `vf_push_within_capacity` and adds the two inclusions. The Rust
body calls that method once. The safe prototype opens the borrow and
proves an ordinary `Result<&'s mut T, T>`. On success it lends just the
new slot. The checked inverse must join **whatever value is then in
the slot** with the prefix and restore its ownership. The rest of the
vector is inaccessible during that loan. On `Err` it restores the
unchanged state. On modeled unwind it first rebuilds the split header.

The `field_trip` client has its own checked safe prototype. Its body
uses the exact functional contract to replace the value through the
reference, end the slot loan, rebuild the array and call `vf_pop`.
The full case returns both inputs without changing the array. On
success the popped value is the replacement. `through_field` names
the lifetimes at the construction site and checks the same contract.

This establishes the entire lifetime of the **temporary receiver**.
The outer client keeps the reference inside the allocator loan.
For an unrelated, pre-existing `Vec<T, &'r A>`, the relation between
`'r` and the allocation would still need proof. For a general owned
allocator `A`, the public push prototype still lacks a derivation for
the full incoming borrow when nonzero-sized storage can expire.

### Recovering the owner on unwind

The same command checks a second client with `panic=unwind`. It starts
with a full borrow of an existing `Vec<T, A>` and its ordinary functional
permissions. The client needs neither an allocator lifetime token in
ownership nor a bound on the allocation lifetime. It uses the two target
copies in the covariant crate. It does not let the inserted slot escape
the call.

[`lend_field`](repros/unwind_raw.rs) opens the allocator field and calls
the same `lend_short` as the abort client. [`lend`](repros/unwind_vec.rs)
records the source header, the borrow end token, the active temporary
vector and the precise array contents. The returned vector owns the
buffer permissions while the original header is suspended.

The [caller](repros/unwind_client.rs) immediately moves the temporary
vector into `ManuallyDrop`. It calls [`apply`](repros/unwind_call.rs)
with the protected header's address. The proof of `apply` calls
`through_field`. Three lemmas connect its clauses to the caller.

| Lemma | Checked transfer |
| --- | --- |
| `enter` | Separate the suspended fields and pass the storage lifetime fact, temporary header, array permissions and both inputs to the round trip. |
| `success` | Recover the local header storage, retire the temporary vector and return both values with their ownership. The original prefix is unchanged. |
| `failure` | Reassemble the local header after the modeled cast unwind. On a push unwind, keep the old spare list. On a pop unwind, end the read loans and retire the last ownership after the decrement, leaving the replacement bits in the first spare slot. |

Retiring the temporary header relinquishes the shared allocator handle.
The allocation block, layout facts, element permissions, buffer address
and allocation ID remain available for recovery. The safe prototype
of `run` intersects the receiver lifetime with a local lifetime and
supplies a fraction of the intersection token to `scope`. Its call
to `handle` uses the shorter function lifetime for the allocator
reference. On **both exits** `run` recovers the fraction, ends the
local lifetime and invokes `resume` with proof that the intersection
is dead. The proof asserts the original allocation ID, pointer,
capacity field, length and initialized prefix before closing the original
borrow. The allocator field is restored with the same allocation ID.
The proof does not claim equality of the allocator's hidden logical value.

The initial single-crate attempt with an early guard failed at stack
cleanup. The verifier still needed `struct_RawVecInner_padding` while
the call's unwind clause left the temporary header split. The new
[driver](repros/allocator_unwind.py) checks the reassembly lemmas in
the provider and exports their external clauses to a second crate.
The interface treats the allocation ID as opaque. The provider verifies
`lend` with `on_unwind_ens false`. The exported contract conservatively
allows setup to fail before the loan, leaving the original resources
intact. The `cancel` lemma checks this conversion. This extra branch
requires rustc's cleanup of both pending inputs to verify.

Keeping owned inputs and the pending answer across ghost lifetime
boundaries caused dead cleanup blocks in the translated code. The client
uses `ManuallyDrop` and moves each initialized aggregate exactly once
with `ptr::read`. In `scope` and `apply`, `Option::take` operates on
known `Some` values, leaving empty options for implicit drop. The MIR
checks constrain the implicit drops to these locals and the pending
inputs or displaced value during cleanup. A second panic during cleanup
terminates. See [destructor unwind coverage](#destructor-unwind-coverage).

The caller runs without function filtering, assumption flags or ignored
unwind paths. The script requires six return events each for `handle`
and `scope` and two for `run`. These count symbolic executions. It
also compares the MIR of `lend_field`, `lend`, `apply` and all three
field functions with a build using public push and pop. The transfer
between crates relies on the driver and rustc. This proof leaves the
general covariance and public push lifetime obligations open.

### Conditional generic obligations

The driver compares the bodies of `RawVec_resources` and `Vec_resources`
against the actual `.own` definitions after normalizing whitespace. It checks
the original inputs and the complete required outputs against the
[RawVec](https://github.com/verifast/verifast/blob/26.10/tests/rust/safe_abstraction/vec/verified/raw_vec/mod.rs#L747-L749)
and [Vec](https://github.com/verifast/verifast/blob/26.10/tests/rust/safe_abstraction/vec/verified/vec/mod.rs#L516-L518)
statements. Only the predicate names change in those comparisons. The
conditional proofs require extra premises and the Vec proof also returns
the decoder evidence. No upstream lemma body enters the crate. The
predicates are ordinary predicates in this experiment, so these checks
do not discharge the front end's unconditional type interpretation rules.

* [RawVec](repros/transport_raw.rs) uses `move_buffer` to preserve the
  allocation block, identity and capacity. Given equal element size and
  alignment, it needs just three observations of the converted inner
  header. The pointer agrees, the allocator field equals the allocator
  upcast and the stored capacities agree for nonzero element size.
  Zero-sized elements use logical capacity `usize::MAX`. `move_spare`
  converts the storage via bytes at the allocation lifetime without
  requiring initialized values. `move_raw_ownership` proves the result with
  `inner: upcast(v.inner)` under these conditions and the subtype premises.
* [Vec](repros/transport.rs) first isolates changing only the allocator.
  `move_allocator` rebuilds the header using `Allocator_upcast`.
  `move_allocator_ownership` carries all the element and storage resources
  through this fieldwise conversion using only the allocator subtype
  relation. It does not need layout or decoding facts.
* For an element type change, `move_owners` uses `own_mono` by induction.
  `move_prefix` now opens the element ownership alongside its bytes.
  The caller's `decode_as` proof may use the ownership, both type
  interpretations, matching layouts and subtyping. It must return ownership
  unchanged and show that the same bytes decode to the upcast value.
  `move_vec` handles an empty prefix without a decoder. For nonempty prefixes
  the generic lemma needs this proof even if the elements occupy zero
  bytes. [A specialized caller](#zero-sized-prefix-conversion) constructs
  the proof from one matching input in that case.
* `move_vec_ownership` reaches the required `buf: upcast(v.buf)` and
  `len: upcast(v.len)` result. In addition to the storage requirements, the
  converted buffer must satisfy the header observations and `upcast` must
  preserve the numeric length. The release has no demonstrated derivation
  of all these facts or of the decoder for generic subtypes. No caller
  supplies an unchecked lemma pointer.

### Diagnostic results

With `VF_VEC_JOBS=8` the supplemental script exited 0 on the Windows
checkout under WSL in **199.9 s** with **541,336 KiB** maximum child RSS.
Both production snapshots matched byte for byte.

| Check | Statements | Proof | Refinement |
| --- | ---: | ---: | ---: |
| Abort | 1,378 | 27.0 s | 49.4 s |
| Unwind provider | 1,100 | 25.8 s | 48.9 s |
| Separate unwind caller | 121 | 0.3 s | Covered by caller MIR checks only |

The statement counts overlap. Both large runs required return events for
the two target copies, all nine accessors, `vf_round_trip`, the coercions
and allocator proofs. `field_insert` had two such events with abort and
three with unwind. `field_trip` had two and six respectively. Both also
required prototype checks. The abort run checked the `through_allocator`
prototype. The unwind provider used the main suite's checked scalar
contract. Each refinement required body comparisons for all eleven
selected methods and their functional copies. The lender and added
clients were identical on the two sides. The separate caller is test code.

Removing `'b: 'a` in `lend_short` failed in rustc with `lifetime may not
live long enough` (2.4 s). Removing `'r: 's` in `field_insert` or swapping
the two inputs to `field_trip` passed rustc before VeriFast rejected
each change. The following **33** expected VeriFast failures are separate
from the 55 main mutations.

| Change or missing proof | Required failure | Wall time |
| --- | --- | ---: |
| Remove stored capacity agreement for nonzero sizes | Logical capacity in `move_buffer` | 24.4 s |
| Remove length identity | Upcast length in `move_vec_ownership` | 25.3 s |
| Remove the original allocator share | Missing `Allocator_share` in `shorten` | 27.2 s |
| Swap input and replacement in `shorten_round_trip` | Wrong bits in the first spare slot on success | 26.5 s |
| Omit the conversion to a share | Missing `Allocator_share` in `lend_raw` | 25.9 s |
| Omit the local type interpretation | Missing `type_interp<A>` in `shorten_header` | 24.2 s |
| Read the owner during the loan | Missing `points_to<A>` | 27.2 s |
| Recover after ending only the shorter lifetime | Missing death token for the longer borrow | 26.4 s |
| Skip recovery | Missing `points_to<A>` while rebuilding the header | 27.0 s |
| Remove `ManuallyDrop` | Missing buffer field permission at implicit drop | 24.9 s |
| Swap input and replacement in `lend_round_trip` | Wrong bits in the first spare slot on success | 25.2 s |
| Derive the target decoder from the remaining facts | Byte equality in `derive_decoder` | 23.1 s |
| Skip the last slot on pop unwind | Missing spare array in `failure` | 23.7 s |
| Skip allocator recovery in `resume` | Missing allocator field in the source header | 24.4 s |
| Remove the guard before `apply` | Missing ownership at the temporary vector's implicit drop | 0.3 s |
| Use the original owner while lending | Missing original `ready` permission | 0.3 s |
| Swap inputs to `apply` | Wrong replacement in the unwind spare list | 0.3 s |
| Resume before ending the outer loan | Missing outer death token | 0.3 s |
| Skip `resume` in the caller | Missing restored `ready` in the prototype | 0.3 s |
| Demand the old spare list on every unwind | Cannot prove `after = spare` in the prototype | 0.3 s |
| Drop the lifetime requirement in `handle` | Cannot supply `lend` with the allocator bound | 0.3 s |
| Use the whole outer loan for `'a` | No proof that `A` outlives that loan | 0.3 s |
| Omit the explicit Rust `'r: 's` bound | Missing inclusion in the safe insert prototype | 26.6 s |
| Skip composition of the two inclusions | Missing storage coverage for `'s` | 25.8 s |
| Omit slot conversion | Missing full borrow when returning `&mut T` | 27.0 s |
| Require the inserted value on recovery | The later value may differ | 25.9 s |
| Omit push unwind header repair | Missing buffer field permission | 26.2 s |
| Omit borrow shortening | Missing shorter full borrow of the view | 24.6 s |
| Assert coverage by the allocator reference type lifetime | Missing relation to `lft_of_type::<&'r A>()` | 27.3 s |
| Omit storage inclusion for the replacement | Local reference cannot access the cell | 23.7 s |
| Skip storage derivation in `scoped_buffer` | Cannot call `lend_round_trip` | 25.3 s |
| Skip storage derivation in `lend` | Cannot close `active` | 24.7 s |
| Swap the inputs at the view boundary | Wrong prefix on pop unwind | 23.9 s |

The [separate failing probe](repros/decoder.rs) gives VeriFast equal size,
equal alignment, the subtype relation, a valid source decoding and source
ownership. `own_mono` establishes the new ownership. The assertion
`of_u8s_::<T1>(bs) == some(upcast::<T0, T1>(x))` still fails. This separates
the byte interpretation gap from the size and header gaps above. The
diagnostic script requires this specific failure.

The same failure also reproduces without Vec. From the proof directory
run the following command after setup.

```bash
"$HOME/.verifast/toolchains/verifast-26.10/bin/verifast" -rustc_args '--edition 2024 -Awarnings -C panic=abort' repros/decoder.rs
```

Deleting the decoding assertion and its matching postcondition in a temporary
copy leaves an ownership-only proof that passed with 38 statements.

### Zero-sized prefix conversion

Run `VF_VEC_JOBS=8 bash repros/zero_transport.sh` from the proof directory
after setup. This supplemental experiment uses the covariant declarations
and the existing functional copies. Neither verification command enables
`-allow_assume`. The common staging code audits the separate fixed harness
and prints its allocator assumption. The driver audits the two crates
again and accepts no local assumptions in either.

**Header.** [The pointer proof](repros/zero_inner.rs) uses
`NonNull_upcast::<u8, u8>` to preserve the entire raw pointer, including
provenance. Applying `NonNull_new_as_ptr` on both sides proves equality of
the `NonNull<u8>` records. This discharges the pointer observation when
the inner header is built by applying `upcast` to each field individually,
as in `RawVecInner_own_mono`. Allocator conversion then uses
`Allocator_upcast`. The numeric stored capacity must still be preserved
for nonzero element size. At zero size the logical capacity is
`usize::MAX` regardless of the stored value. `move_raw_fields` transfers
the raw resources and spare storage under precisely this distinction
and the layout and allocator premises.

**Initialized elements.** The [prefix proof](repros/zero_prefix.rs)
separates moving storage from moving the header. For a nonempty prefix
the two element types must be zero-sized with equal alignment and the
source type must be a subtype of the destination type. The live target
input must equal the upcast of the first source value. The equality
relates values only. Each element still needs its own ownership
permission. There is no length bound below
`usize::MAX`.

1. `observe_source` opens and restores the first initialized cell at
   the allocation lifetime. Its zero bytes decode to `some(head(xs))`.
   `observe_value` uses ordinary stack points-to and proves that the same
   empty sequence decodes to the supplied input at the target type.
2. `move_storage` constructs a local `decode_as` lemma. Any byte sequence
   accepted by its precondition has length zero. Functional equality
   of the source decoder forces the value to equal `head(xs)`. The
   matching input therefore proves decoding at the target type. The
   empty prefix takes a separate branch without opening a cell.
3. [The existing recursion](repros/transport.rs) applies this proof
   at every initialized cell. It returns the very same lemma pointer
   so VeriFast can consume it at the end of its scope. The more general
   `prefix_decoder` predicate hides the pointer identity. The separate
   `move_owners` recursion still transfers each individual owner with
   `own_mono`, even when every address and value agrees. Spare storage
   is transferred separately. The proof needs neither `Copy` nor a
   restriction on destructors.

**Relation to the required result.** `move_zero_ownership` opens the
ordinary `Vec_resources` predicate and establishes the exact
`buf: upcast(v.buf), len: upcast(v.len)` expression, returning the sample
intact. The [driver](repros/zero_transport.py) compares the resource
definition and checks the inputs and result against the pinned
`Vec_own_mono` statement. For a nonempty source, `observe_source` proves
that the `some` arm of `agrees` applies. The additional hypotheses include
the matching sample, size and alignment constraints, numeric length
preservation, and agreement of pointer and allocator after the
whole-buffer upcast. The fieldwise theorem does not equate that opaque
buffer upcast with the constructor. This is a conditional ownership
proof. The general automatic variance obligation remains open.

**Fieldwise client.** In [the two Rust functions](repros/zero_client.rs),
`prepare_zero` takes the address of the actual input, proves conversion
and returns both arguments. Taking the sample in the calling function
itself led to a dead-code diagnostic at its closing brace with unwind
enabled. The helper has no call, drop or unwind edge in rustc MIR.
`after_zero` requires a target-typed header built with the fieldwise
constructor and the original source storage. The client uses both
arguments in `vf_round_trip`. It recovers the converted prefix, header,
length, capacity and both values. With room, it also proves that the
replacement occupied the spare slot after pop. At capacity the inner
client returns both values directly. On unwind the prefix is either
the converted original or that prefix extended by the replacement.
The outer contract retains the spare range without claiming that the
old spare bytes decode to particular values in the new type. The MIR
comparison checks the two helpers against the public call path and
excludes implicit drops in both. The earlier drop qualifications still
apply inside the round trip.

**Owned client.** [`after_move`](repros/zero_move.rs) takes the original
`Vec<T0, A>` by value, a writable uninitialized location for a
`Vec<T1, A>` and the two owned target inputs. Its caller supplies no
converted header, allocator subtype, length upcast or pointer equation.
The client explicitly rebuilds the header using the same allocator.
This is an unsafe test client with a verified contract. It does not
supply the compiler's implicit variance rule.

1. The source and both arguments move together into `ManuallyDrop`.
   This avoids an intermediate cleanup path that VeriFast reported as
   dead code when the inputs were protected separately. `move_storage`
   converts the prefix and spare storage. With length zero the entire
   buffer is spare. Equal size and alignment suffice for the element
   types, including unrelated nonzero-sized types with allocated
   storage. There is no decoding, ownership conversion or sample
   equality on that branch.
2. [`take_inner`](repros/zero_take_inner.rs) reads the actual
   `RawVecInner<A>` field once. The result uses the same inner value,
   allocation identity and logical capacity. The source location
   retains its physical bits. The proof transfers its only `RawVec`
   permission to the new header. [`take_header`](repros/zero_take_header.rs)
   also requires the converted typed storage, carries it through the
   move and restores the original numeric length.
3. The client writes the new header before reading the pair of inputs
   and calling the round trip. On return the destination owns the
   original buffer with the converted prefix, and the caller receives
   both input values. The unwind contract retains the destination
   header permissions and the exact prefix in both failure cases.
   The old storage is never dropped or reused. Neither header is
   accessed through a cast to the other Vec type.

The driver compares all three functions' MIR with the public call
path. It checks the protected aggregate, the inner field read, length
and buffer construction, the destination write, input read and call
order. None of the three functions has an implicit drop or cleanup
block in the checked MIR. The target bodies and the earlier round
trip keep their existing unwind qualifications.

**Callback diagnostic.** A direct mention of `of_u8s_`
in the precondition of a locally produced generic lemma pointer fails
even for the identity operation below. On 26.10 the trace reaches
`Producing function type precondition` and reports `Unbound variable
'T_typeid'`. In the [producer](https://github.com/verifast/verifast/blob/26.10/src/verifast.ml#L351-L360)
this happens before executing the supplied body. The shared decoder
now packages the same assertions in two ordinary predicates. The caller
and the callback explicitly close and open them. Both directions and
consumption of the local pointer are checked in the positive run.

```bash
(
  work=$(mktemp -d) || exit 1
  cd "$work" || exit 1
  trap 'rm -f identity.rs; rmdir "$work"' EXIT
  cat > identity.rs <<'RS'
#![no_std]
/*@
lem_type decode_nil<T>() = lem(x: T);
    req of_u8s_::<T>(nil) == some(x);
    ens of_u8s_::<T>(nil) == some(x);

lem identity<T>()
    req true;
    ens true;
{
    produce_lem_ptr_chunk decode_nil<T>()(x) {
    } {
    }
}
@*/
RS
  "$HOME/.verifast/toolchains/verifast-26.10/bin/verifast" -verbose 1 \
    -rustc_args '--edition 2024 -Awarnings -C panic=unwind' identity.rs
)
```

**Results on the shared checkout.** Both snapshots matched byte for
byte. The extended script completed in **160.9 s** with **541,704 KiB**
maximum child RSS. VeriFast executed both target copies, all nine
accessors, the five client and helper functions and the round trip
in both runs. The driver required the local lemma precondition,
postcondition and final pointer consumption events. Both refinements
checked all eleven public methods and their functional copies.
The new clients and helpers were identical on both sides. The
statement counts overlap.

| Mode | Statements | Proof | Refinement |
| --- | ---: | ---: | ---: |
| Abort | 1,176 | 25.2 s | 49.4 s |
| Unwind | 917 | 25.8 s | 47.5 s |

All **28** isolated mutations failed in the intended functions with
unwind enabled. The original 13 cover the fieldwise client, the
shared conversion proof and the conditional ownership result. Removing either pointer step or overlooking numeric
capacity broke the header proof. Losing either observation, dropping
the input equality, omitting recursion or omitting ownership transfer
broke the prefix proof. The whole-buffer result failed independently
without length preservation, buffer agreement or the matching sample.
Swapping the inputs and omitting the replacement on unwind each broke
the client's prefix guarantee.

The owned client adds **15** controls. Seven inserted assertions
probe the state after the destination write. They try to rule out
the empty prefix, the zero-sized empty case, each of zero and positive
capacity at nonzero stride, unrelated element types, and lengths
`usize::MAX - 1` and `usize::MAX`. All seven assertions failed. This
guards against silent exclusions in this proof without demonstrating
logical consistency of the entire verifier. The other eight controls
test a missing subtype condition, unequal sizes, missing alignment
agreement, duplicate raw ownership, a zeroed length, skipped storage
conversion, a mismatched input and reversed arguments on unwind.

The shared decoder change also passed a fresh
`VF_VEC_JOBS=8 bash repros/transport.sh` run in **210.1 s** with
**541,532 KiB** maximum child RSS. Its abort, unwind and independent
caller proofs checked 1,380, 1,102 and 121 statements. Both refinements,
all 33 expected VeriFast failures and the rustc rejection passed.
The original diagnostic for a general decoder still fails as expected.

### Shortening stored mutable references

Run `VF_VEC_JOBS=8 bash repros/refs.sh` in the proof directory after setup.
The [unsafe client](repros/refs_client.rs) consumes `Vec<&'b mut T, A>`
and two `&'a mut T` values. The length and capacity are symbolic.
It handles empty, full and partially filled vectors with generic
referents and allocators. The client includes a linear pass over the
initialized references. This establishes a way to use the target
methods after an explicit conversion. The implicit, constant-time
coercion of a complete Vec remains open.

**Inputs.** Rust checks `'b: 'a`. The ghost contract requires
`lifetime_inclusion('a, 'b)`. The source supplies its Vec predicate,
initialized array, spare storage and one full borrow at `'b` per
stored reference. The caller also supplies writable uninitialized
header storage, both argument permissions and the thread token.
There is no caller premise for size, alignment, the converted header
or a decoding equation.

**Source ownership.** [`source_owners`](repros/refs_slots.rs) proves
by induction that these borrows suffice for ordinary `foreach(xs, own(t))`.
It uses [`close_ref_mut_own`](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/general.rsspec#L190-L192)
once per reference. The conversion uses the borrows directly so it
can shorten them. No inverse rule was found in the pinned prelude.
After closing ownership, an attempt to retrieve the original full
borrow fails. In the actual slot proof, knowing the lifetimes are
ordered and the addresses agree still leaves both `is_subtype_of`
for the two reference types and `upcast(old) == old` unproved.
The general [`own_mono` rule](https://github.com/verifast/verifast/blob/26.10/bin/rust/rust_belt/general.rsspec#L342-L348)
needs the former and gives ownership at the upcast value. These
obligations prevent using it directly to eliminate the per-element
borrow premise in this client.

**Layout.** The earlier [region probes](#pinned-release-probes) could
not derive reference layout equality from lifetime inclusion. The
[safe Rust helper](repros/refs_layout.rs) compares size and alignment
for two arbitrary types. `refs_match` instantiates that helper with
the two named reference types. VeriFast checks the safe prototypes
and bodies of both functions, including both directions of the
Boolean result. The driver requires matching Rust and ghost arguments
at both call sites since MIR erases the lifetime names.

The caller branches on the result. In the mismatch case the client
returns the original vector with its exclusive borrows, allocation,
prefix and exact spare list. The destination remains uninitialized
and both argument references are returned. The mismatch branch
has an actual return and a checked postcondition. It uses no
unreachable assertion. In the matching case the comparison supplies
the two layout facts required by the conversion.

Separately, the driver compiles the client calling the public methods
with `-Copt-level=3 -Zunpretty=mir`. In both panic modes, the generic
`refs_match` body reduces to `_0 = const true` and a return. The
optimized client writes the header and calls `round_trip` with no
fallback that returns the original vector. A compiler-only mutation
compares `&mut T` with `&mut [T]`. It must reduce to false, return the
original vector and omit the header write and the round trip. This
control checks the optimized branch selection without running the
mutant through VeriFast. No compiled result is fed back as a ghost
assumption. The explicit slot loop remains in the checked client.

**Transfer.** The client protects the source with `ManuallyDrop`,
computes the comparison and reads the header once at its original
type. Opening destination storage conditionally before the read avoids
a dead cleanup edge across a proof step. Rust checks the shortening
on the value assigned to `short` in the matching case. After writing the
destination header, [`shift`](repros/refs_vec.rs) reads its actual
length and [buffer pointer](repros/refs_raw.rs). It obtains a temporary
allocation lifetime token using `Vec_inv2` and the function lifetime.
The source buffer still carries the original reference type.

[`shorten_all`](repros/refs_slots.rs) splits the prefix at the current
index. Each completed slot owns a shorter reference. Each remaining
slot retains the longer reference and its exclusive borrow. The
concatenation of the completed values and the shortened remainder
equals the pointwise image of the original list. The [driver](repros/refs.py)
uses the same `exclusive` and `shorter_refs` definitions as the
[earlier prefix proof](repros/regions.rs).

For each slot, `shorten_one` performs a typed read, converts the
storage permission through bytes and uses `full_borrow_mono` once.
It writes the shortened reference at the same address. This write
establishes the new initialized value. Omitting it leaves the
`of_u8s_` obligation for the shorter reference unsolved. The loop
checks pointer offsets and the index increment. It never visits
the spare suffix. The proof makes no separate termination claim.
[`move_spare`](repros/transport_raw.rs) transfers
that suffix without requiring initialized values. Its postcondition
leaves the spare contents unspecified. The resulting Vec has the same
allocator, allocation identity, buffer address, capacity and length.

**Target calls on matching layouts.** With space, the round trip pushes one
reference, replaces it through the returned slot and pops the second
reference. At capacity, push rejects the first reference and the
second stays with the caller. On either normal path the client
returns both inputs and the destination owns the converted prefix
in order. The unwind contract distinguishes the original converted
prefix from that prefix followed by the replacement on the pop path.
It retains the corresponding partial header permissions. The same
[model limits](#trusted-dependencies) apply to reference aliasing and
unwind. No destructor of a retired source header is required.

**Checks.** The shared checkout run took **140.2 s** with **541,564 KiB**
maximum child RSS. VeriFast checked 109 statements for the isolated
slot and layout proofs, 1,115 for abort and 858 with unwind enabled.
The isolated run uses unwind checking without skipping unspecified
functions. The complete runs each select the 11 functional copies,
the round trip, all nine additional Rust functions, `source_owners`
and `move_spare`. The driver audits their crates for local assumptions.
It compares the nine functions' MIR against the public call path,
checks access order and rejects implicit drops or cleanup blocks in
them. Both refinements cover the public methods and their copies.
The scalar limit contract for unwind comes from the abort proof as
in the main suite. Both production snapshots matched byte for byte.

All 38 VeriFast controls failed in the expected function for the
required reason.

* The 21 isolated controls include four checking the size, alignment
  and named lifetime arguments, three testing the source ownership
  proof and two testing subtype and upcast facts. Twelve more check
  the missing write, duplicate ownership, lost borrow, size and
  alignment, token use, wrong index, early exit and order.
* The 17 full-crate controls include a fallback with swapped inputs,
  loss of the source on mismatch, a claim of empty spare storage,
  duplicate source ownership on success, the wrong count, a missing
  spare suffix, skipped conversion, missing lifetime inclusion, swapped
  arguments to the round trip and the wrong unwind prefix. Seven
  assertions probe coverage. Three of these try to exclude nonzero-sized
  elements after conversion in a full nonempty vector, a nonempty
  vector with space or a vector of length at least two. These checks
  guard against accidental exclusions. They do not prove consistency
  of the verifier.

Rustc independently rejected removal of `'b: 'a` at the header coercion.

### Keeping the prefix with the caller

Run `VF_VEC_JOBS=8 bash repros/frame.sh` in the proof directory after setup.
Both methods now have a separate functional proof in which at most one
element slot is accessible. This makes it possible to push, replace and
pop through a shorter reference lifetime while the caller retains all
of the original elements. No prefix traversal or store is needed.

**Generic method contracts.** The [driver](repros/frame.py) starts from
the same covariant body checks as the main suite. The private copies
keep their generic `T, A`, actual instructions and nine checked
accessors. Only annotations change. In each case the caller retains
all resources outside the call's precondition by the frame rule.

| Branch | Element resources supplied to the method | Normal result |
| --- | --- | --- |
| Push at capacity | Empty spare range | Same header and `Err(value)` with the original owner |
| Push with room | The first spare slot, with no initialization requirement | Exact `Ok(p + n)`, length `n + 1`, initialized slot and owner |
| Pop on empty | No slot | Same header and `None` |
| Pop on nonempty | Last initialized slot and its owner | Exact `Some(last)`, length `n - 1`, removed slot available as spare |

The Vec header predicate still carries allocation identity, allocator,
logical capacity, alignment and length. With the prefix unavailable,
the byte offset bound follows from `Vec_inv2` and division by the element
size on the nonzero branch. At zero stride the offset is zero. Push
applies `aligned_offset` to a ghost list of `n` Boolean values, so the
induction uses just the length. There is no runtime list or bound on `n`.
The original `assert_unchecked` in pop remains checked. The round trip
still tracks the inserted value with a ghost cell, lends the exclusive
slot, replaces its contents, ends the loan and gives exactly that slot
and its new owner to pop. A full push returns the original argument
and the unused replacement.

**Caller and ownership.** [`via_frame`](repros/frame_client.rs) borrows
a `Vec<&'b mut T, A>` and receives two `&'a mut T` values. The unsafe
caller contract requires the header, buffer, ordinary `foreach(xs, own(t))`,
spare range, both arguments' owners, thread token and an uninitialized
scratch header location. Rust checks `'b: 'a`. The proof uses no
per-reference full borrow, explicit ghost lifetime inclusion between
these lifetimes, or layout premise. The [layout helper](repros/refs_layout.rs)
checks size and alignment. On mismatch the caller returns both inputs
without touching the Vec. The compiler check below selects the matching
path for arbitrary `T` and `A` in this build.

1. The client reads the original header once, lets Rust shorten its
   type by value and writes the scratch header. It opens destination
   fields before source fields and checks both typed padding permissions.
   The opposite order in 26.10 led to a missing source-lifetime padding
   chunk at the destination during the write. A negative check asks for
   exactly that wrong permission.
2. [`move_header`](repros/frame_vec.rs) transfers the unique Vec
   predicate using equality of the inner RawVec value and length.
   The original header retains physical storage. `prepare_slot` splits
   off zero spare slots at capacity and one otherwise. Only this
   subrange changes storage type, via [`move_spare`](repros/transport_raw.rs).
   All initialized slots and their owners stay at `'b` in the caller.
3. The round trip uses the temporary header and that subrange. The
   client transfers the header permission back and `return_slot` rejoins
   the spare range at its original type. It proves exact preservation of
   the prefix and all spare entries beyond the first, along with the same
   allocator, allocation identity, address, capacity and length. The
   touched slot is spare again. Its decoding at the old type is
   unspecified. The two references are returned to the caller.
4. The scratch location is returned as raw storage only. Its bits must
   never be used to drop a second Vec. The successful proof cannot
   obtain a second Vec predicate while the temporary one is active.

**Unwind.** The driver inserts the `via_frame` unwind postcondition
into the precondition of `recover_frame`, renaming only `currentThread`
to the lemma's thread argument. VeriFast checks this separate recovery
step. On the push path it closes the partial read-only header loans.
On the pop path it closes the nested loans after the decrement, opens
the last-slot permission and returns the replacement's owner separately
while making its slot spare. Both cases recover the original Vec,
all original elements and the unchanged tail of the spare range.
This is a proof about resources available to cleanup code. It does
not add a Rust unwind handler or promise to return both arguments on
panic. The [destructor qualifications](#destructor-unwind-coverage)
still apply.

**Validation.** The shared checkout run took **155.8 s** with **541,336 KiB**
maximum child RSS. VeriFast checked 605 statements in abort mode
and 603 with unwind enabled.
Both production snapshots matched byte for byte. The runner compares
the executable tokens before and after the proof changes. It matches
the methods and the round trip against public MIR, checks the caller
against direct public calls and runs both refinements. The optimized
generic public caller has only a header read, a header write, a mutable
borrow of the scratch header and the call followed by return. The
driver checks the complete instruction sequence in both modes after
removing storage markers. The guard reduces to true.

The 23 required VeriFast failures include the nine original target
mutations, a write addressed from index zero, attempts to take the
missing prefix and spare tail, two maximum-length checks and nine
client or recovery errors. The wrong-reference mutation retains the
already computed base and returns it, so the failure is the exact
`Ok` address obligation. Rustc rejects removal of `'b: 'a`. The script
audits the two crates without `-allow_assume`. It reuses the abort
scalar proof for unwind. The main suite keeps its full-vector loan
clients and ordinary prototype checks. This supplemental pair of
crates links the new caller in place of the other loan clients.

**Limit.** A temporary header plus one slot suffices for this exact
sequence. The proof cannot read or return a previously stored element
through the shorter type. It does not derive general `Vec_own_mono`,
supply a Rust aliasing model or discharge the ordinary push prototype's
allocator lifetime premise.

### Recovering the full vector contracts

Run `VF_VEC_JOBS=8 bash repros/partition.sh` from the Vec proof
directory after setup. Both public method bodies now have an additional
check with the [one-slot contracts](#keeping-the-prefix-with-the-caller).
The safety proofs start with a complete receiver. They pass only the
header and the required slot to the method, retaining the other ranges.
Before converting the result to ordinary Rust ownership, they establish
the same full-vector postconditions as the main proof.

The [driver](repros/partition.py) reads each `ens` and `on_unwind_ens`
from [the verified methods](verified/vec/mod.rs). It turns each clause
into an assertion, renaming the thread, result and initial header to
the variables in the prototype. The verbose trace must show each
normal assertion twice, once on each branch. The unwind run must also
visit each cleanup assertion once. The abort run must visit neither.
The log checks also require the two bodies and their generated safe
prototypes, nine accessors, two safe callers and the storage lemmas.

**Where ownership goes.** The [array lemmas](repros/partition.rs)
distinguish positions by logical length even if all addresses coincide.

* `split_last` separates the final initialized cell and its owner for
  nonempty pop. The caller keeps all spare storage. `put_spare` returns
  the retired slot to the front of that range. On the modeled unwind
  after the length decrement, the read has yet to occur. `rejoin_last`
  reconstructs the original initialized sequence and all owners.
  This proves the old unwind clause before `restore_header` and
  `retire_last` restore the shortened vector. Empty pop takes no cell.
* `split_spare` gives push a range of length zero at capacity or one
  spare cell otherwise. The cell may be uninitialized. The caller uses
  `saved_tail` to keep later cells separate until the method returns. `join_spare`
  recovers the exact range on failure or unwind. On success the old
  prefix, new slot and untouched tail establish the full postcondition.
  `lend_slot` then lends the slot exclusively. The checked inverse
  restores the vector with arbitrary replacement contents.

**Ordinary storage client.** The [safe wrapper](repros/partition_client.rs)
calls `round_trip` directly through a transparent view of `&mut Vec<T, A>`.
The view contains the ordinary array resources, with no storage token
or extra lifetime premise. Its prototype splits the spare range and
retains the entire initialized prefix. The round trip lends the new
element, replaces it, ends the loan and pops it. At capacity it
returns both inputs immediately. The wrapper checks the original
buffer, length, allocation identity, capacity, prefix and element
owners on both exits. It also checks the exact spare list.

| Exit | Spare list after reassembly |
| --- | --- |
| Full, or modeled unwind in push | Original list |
| Successful round trip, or modeled unwind in pop | First entry records the replacement bits and all later entries are unchanged |

The first spare entry confers no element ownership. On normal return
both owners accompany the returned values. On the modeled pop unwind,
`retire_input` separates the replacement owner and the prototype permits
leaking it, as in the main proof. The [destructor qualifications](#destructor-unwind-coverage)
still apply. An initial version with ghost statements around an
intermediate result failed the unwind dead-code check. Moving the
split and join into the prototype leaves just the direct call.
The caller MIR check rejects added cleanup, drops or other calls.

**Evidence and limits.** The shared checkout run took **238.9 s** with **550,624 KiB**
maximum child RSS. VeriFast checked 978 statements in abort mode
and 1,025 with unwind enabled.
Both production snapshots matched byte for byte. The public proof uses
the [original elided push signature](#original-elided-signature).
The driver identifies its lifetime with a failing rebinding probe in
each mode. The positive run independently checks that lifetime against
both the receiver and the result. The original and staged push borrow
constraints and MIR match. All selected methods have the same MIR
with and without the fixed-parameter marker. Both refinements compare
the annotated methods with production using the original covariant
type declarations. Pop retains the previously refined local bindings.

The 30 required VeriFast failures include 14 checks of the bodies,
10 of the public prototype proofs and 6 of the clients. They cover
all nine original executable mutations, maximum lengths, access to the
hidden ranges, wrong return values, stale or absent storage, missing
unwind reconstruction, overlapping ownership and an invalid static
loan. A separate refinement run rejects an increment of two.
Separate tests changed each original snapshot by one byte in isolation.
Both stopped at the source check with exit code 1. The shared changes
to `frame.py` preserved all 522 staged files byte for byte and all 23
controls of that earlier proof.

Neither run enables `-allow_assume`. The unwind check imports the
scalar contract verified in the abort run. The fixed-parameter
harness and [conditional backing](#conditional-storage-support)
remain part of this public proof. The ordinary allocator lifetime
bound and general covariant ownership proof remain open.
The integrated suite and its assumption audit are unchanged.

### Checking storage for one operation

Run `VF_VEC_JOBS=8 bash repros/entry.sh` in the proof directory after
setup. The [single-operation view](repros/entry.rs) carries a mutable
reference to the existing vector. A private zero-sized marker keeps the
view local to the thread. The two safe wrappers `offer` and `take_last`
consume the view and call the public methods. The proof checks their
results against the same full-vector postconditions as the
[public checks](#recovering-the-full-vector-contracts).

**Why the current length matters.** A full vector can only reject an
insertion. Its allocation can have positive size and a limited lifetime.
The current borrow needs no storage bound to justify that rejection.
If pop creates a spare slot in this vector, a new insertion could return
a reference to that slot. Checking the length again prevents reuse of
the earlier permission after the length changes.

| State at the start of the operation | Evidence for the full receiver lifetime |
| --- | --- |
| Full, including nonempty expiring storage | No allocator or storage lifetime bound |
| Zero-sized elements, including logical capacity `usize::MAX` | No allocator or storage lifetime bound |
| Spare space with storage covering `'static` | The existing static lifetime rule suffices |
| Spare space with nonzero-sized elements on other storage | The receiver lifetime must fit in the allocation lifetime |

**Borrow and recovery.** The ghost function `need` selects `'static` for
a full vector or zero-sized element. Otherwise it selects the storage
lifetime. Choosing `'static` in the first two cases says nothing about
the allocation lifetime. The reference itself always has the lifetime
of the view.

1. `record_open` starts from an opened ordinary borrow. It records
   `need` in a fresh ghost cell, keeping one half with the caller
   and one inside the borrow. The checked inverse gives the lender
   back the ordinary header, initialized elements, owners and spare
   array, even if the length has changed.
2. `same_duration` proves the four cases above. `Entry_own_mono` can
   shorten the view. `begin_entry` uses agreement between the two
   halves to recover the condition on the **current** buffer. The
   ordinary owner holds no extra allocator token.
3. On successful push, `offer` records the new requirement and lends
   only the inserted slot for the full lifetime of the view. The
   inverse reassembles the vector with any future owned value.
   The other paths use `finish_entry`, which recomputes `need` from
   the restored length. Both halves of the record are eventually
   discarded. No vector or element ownership is stored in the cell.
4. `take_last` accepts the same view. It can pop from a full vector
   with expiring storage without proving the old borrow fits in that
   storage. The updated record can name a shorter lifetime, and the
   consumed view cannot be reused. Standalone pop still has the
   weaker requirements of the original proof.

**What starts from ordinary storage.** `record_closed` opens a
closed ordinary borrow with its own lifetime token. It proves that
the allocator type lifetime fits in the recorded lifetime.
`local_entry` then suffices for a child borrow covered by that type.
The safe `inspect` client starts with an ordinary borrowed view,
intersects a fresh lifetime with its function lifetime and reborrows.
The private unsafe helper `observe` constructs an `Entry` at that
duration and uses the checked `len` accessor. It returns the child's
token. The client ends the child, recovers the original closed borrow
and returns the same pointer with the observed length. A first version
that instantiated the view directly in a `let_lft` block failed with
`Unbound variable ''s_typeid'`. Binding the child at the helper's
reference argument avoids that translation failure.

The separate safe `exchange` client starts with an `Entry`. It calls
`offer`, replaces the value through the returned reference, ends
the loan and calls `take_last`. The one-slot contracts track the
displaced and popped values. At capacity the caller gets both inputs
back. The wrapper and client checks include both modeled unwind paths
and retain the [destructor qualifications](#destructor-unwind-coverage).

**Validation.** The shared checkout run took **299.8 s** with **539,456 KiB**
maximum child RSS. VeriFast checked 1,231 statements in abort mode
and 1,300 with unwind enabled. The earlier public suite ran alongside
it after the shared driver changes. That run took **281.8 s** with
**550,684 KiB** maximum child RSS and again checked 978 and 1,025
statements, two refinements, 30 controls and the incompatible increment.
The [driver](repros/entry.py) checks body selection, generated safe
prototypes, full postcondition visits, the two production snapshots,
the public push borrow constraints and MIR. It compares all five new
functions against the same calls with production definitions and
checks the cleanup drops. Both refinements use the original covariant
type declarations. The separate increment-by-two mutation must fail
refinement.

The 14 body controls include the nine original target mutations. The
21 new controls reject a stale record, mismatched key, skipped setup,
lost parent, missing unwind restoration, overlapping ownership, an
incorrect popped value and unsupported lifetime claims. In particular,
requiring the storage to cover a nonempty full receiver fails in both
wrappers. Removing the coverage requirement for a nonzero-sized
insertion fails when closing `Entry` ownership. An independent control
rejects inferring that the ordinary receiver fits in the allocator
type lifetime.

**Limit.** The public prototypes still run with the fixed-parameter
harness and [conditional backing](#conditional-storage-support).
The new argument is checked at the caller boundary through the public
functional contracts. It does not derive the missing lifetime relation
for arbitrary successful insertions from `&mut Vec<T, A>` alone.
Neither supplemental run enables `-allow_assume`. The ordinary main
proof and its one explicit lifetime assumption are unchanged.

### Returning the ordinary loan and both values

Run `VF_VEC_JOBS=8 bash repros/scoped_entry.sh` from the proof directory.
The [caller](repros/scoped_entry.rs) connects the closed loan from
`inspect` to the push, replacement and pop from `exchange`. The
[previous proof](#checking-storage-for-one-operation) checked those
steps separately. The new `scoped` function is safe Rust. It takes
`Loan<'a, T, A>`, a view containing one mutable reference and zero-sized
markers, and two arbitrary owned elements. It returns the same
reference and both elements in order.

| Path | Checked result |
| --- | --- |
| At capacity | The rejected input and unused replacement return to the caller. All spare storage is unchanged. |
| With space | The first result is the displaced input. After the slot loan ends, pop returns the replacement. Its former slot is spare. |
| Modeled push unwind | Restore the original header and spare range, then return the loan to the lender. |
| Modeled pop unwind | Restore the shortened header and retire the last slot. Its owner can be leaked as in the main proof. Return the loan to the lender. |

The implementation proof checks the same buffer, length, allocation
identity, base, capacity, initialized prefix and element ownership
before closing on every path. On return, `scoped` proves equality of
the pointer and both values. Its returned loan hides the internal
sequence behind the ordinary contents predicate again.

**How the borrow ends.** The safe prototype opens the loan and
creates a child by intersecting the parent lifetime with a fresh one.
The parent keeps the end permission and any unused fraction of the
fresh token. The safe function `inside` receives the child. Its own
function lifetime fits inside both the child and the type lifetime of
`A`. Shortening the child to that duration satisfies `local_entry`
without a token stored in the vector. The inner call returns the
borrowed fraction on both exits. Ending the fresh lifetime recovers
the original closed loan. The body does this on return and the
prototype handles unwind. The discarded handle on unwind is already
closed. The lender retains its recovery right.

**Why there are two checks.** A local call in VeriFast uses the
definition's functional contract. This exposes pieces of the header
on unwind. Rust can go directly to cleanup before the caller can
reassemble them. As in the [returning client](#returning-both-values-in-one-crate),
the [driver](repros/scoped_entry.py) checks the private
[interface](repros/scoped_entry.rsspec) first, then uses it in the
caller. Both passes check both public targets, their prototypes,
the nine accessors and the Entry proofs.

* The first pass checks `perform`. Its prototype constructs the
  temporary view with `local_entry` and opens it with `begin_entry`.
  It retains the prefix and spare tail, calls the body on at most
  one slot and restores the whole vector with `finish_entry`. The
  Rust body calls `exchange` and unwraps the proved `Some`. The
  cast preserves the pointer. The sole call uses `V = Vec<T, A>`.
* The second pass checks `inside` and `scoped` with the same
  `perform` header. Only this pass omits the inline proof of
  `perform`. Only the first omits the two caller proofs. The driver
  checks identical header bytes, Rust text after erasing annotations
  and identical compiler MIR. It compares all five new bodies with
  their counterparts on the production declarations and checks
  the call sites and drops.

The two callers move values through options across the local lifetime
blocks. Each `take` sees `Some` and leaves `None`. An uninitialized
output variable produced a dead cleanup block at the end of each
function. Starting both outputs at `None` makes cleanup defined on
either exit. The proof uses `Returned<T, T>` for the safe result
after an explicit tuple ownership close failed with `No such predicate
instance`. The [implicit destructor limitations](#destructor-unwind-coverage)
still apply.

**Validation.** The shared checkout run took **315.8 s**, with
**541,880 KiB** maximum child RSS. Both production snapshots matched
byte for byte. Both refinement checks passed and the incompatible
increment failed refinement.

| VeriFast statements checked | Abort | Unwind |
| --- | ---: | ---: |
| Implementation of the private interface and shared proofs | 1,295 | 1,380 |
| Safe callers and shared proofs | 1,334 | 1,404 |

The earlier Entry suite ran alongside this check after changes to the
shared scripts. It took **290.0 s** with **541,044 KiB** maximum
child RSS. It again checked 1,231 and 1,300 statements, both
refinements, 35 negative proof checks and the incompatible increment.

The 14 target checks include the nine required body mutations.
The 19 additional checks include weakening the interface precondition,
promising the wrong value or no unwind, demanding a larger lifetime
fraction, duplicating access, skipping either header restoration,
interchanging the inputs or outputs and failing to end the child
on either exit. A separate control rejects the assertion that the
whole input borrow to `inside` fits the allocator lifetime.

**Limit.** The proof derives coverage for a call that keeps the
inserted reference local. It does not derive coverage for returning
that reference for an arbitrary incoming borrow. The public methods
still use the fixed-parameter harness and conditional storage proof.
Neither pass uses `-allow_assume`. The main ordinary prototype retains
its one explicit lifetime assumption. Both refinement comparisons
use the original covariant declarations.

### Converting a closed slot loan

Run `VF_VEC_JOBS=8 bash repros/closed_slot.sh` from the proof directory.
The [driver](repros/closed_slot.py) builds on the [one-slot public
proofs](#recovering-the-full-vector-contracts). Its new result concerns
the step between closing the receiver and returning `Ok(&mut T)`.
Given a closed loan of the slot together with storage support,
[`activate_slot`](repros/closed_slot.rs) produces a closed loan of the
ordinary reference contents. The conversion requires neither a token
for the reference lifetime `k` nor a proof that storage outlives `k`.
Opening the receiver and later accessing the returned reference still
require their respective tokens.

**The two directions.** For a nonzero-sized element, the forward
implication uses the storage fraction `f` to open the typed slot. It
keeps the resulting permission to close the same address with the
same fraction in a separate predicate called `receipt`. The reverse
implication accepts any later owned value of `T` at that address.
It uses the permission to put the later value back under the storage
lifetime and recover `f`. For zero-sized elements the proof changes
the lifetime of an empty byte representation, uses a static token
and reverses that conversion. It keeps the logical value and element
ownership throughout.

VeriFast checks both implications before `full_borrow_implies` can
change the contents of the loan. `full_borrow_split` then separates
the reference from the receipt. The proof discards the closed handle
to the receipt. The lender retains the right to recover the original
joint contents when the loan ends. The driver excludes calls to both
`full_borrow_at_lft_to_full_borrow` and `frac_borrow_lft_incl` from
the generated Vec module and client.

**Where storage support comes from.**

| Case | What the proof checks |
| --- | --- |
| Zero capacity or zero-sized `T` | `plain_owner` constructs the owner from the ordinary vector and arrays. There is no storage token to supply. A successful insertion itself implies positive capacity. |
| Storage covers `'static` | `plain_owner` can use a static token, leaving the caller's resources untouched. |
| Positive capacity, nonzero-sized `T`, expiring storage | `supported_owner` uses `Vec_inv` and a fraction of the token for the type lifetime of `A`. The lender keeps the right to reverse the trade if it gets the same fraction of storage back. |

The supplemental public owner hides the fraction. Arbitrary moves or
replacement of a whole vector do not give the lender a proof of
recovery of that specific fraction. The [client](repros/closed_slot_client.rs)
keeps the fraction explicit across a local loan instead. Its safe
entry `keep_prefix` starts from an ordinary borrowed view. If the
vector is full, the input and unused replacement come back without
making a slot loan. On success, `round_trip` uses the function
lifetime for funding and the intersection of the receiver and a fresh
lifetime for the loan. When funding is necessary it trades half the
function token. The check of storage coverage at that trade is essential.

The public path uses the ordinary reference contents. The client
uses the same conversion with half a ghost cell attached to the
slot. The outside half identifies the value seen by `mem::replace`.
After updating the record and ending the loan, the client recovers
the replacement, repays the trade and proves it has the full function
token and the original receiver fraction before pop. The wrapper
checks the preserved prefix, buffer, length, exact spare range and
both outputs. It also checks the spare range and prefix on modeled
unwind.

**Scope and evidence.** The public prototype harness still fixes
the RawVec parameters and uses conditional backing. Both targets have
the complete postcondition assertions used by the one-slot proof.
The public push keeps its elided receiver lifetime. The driver checks
MIR and refinement with the original covariant declarations as well.
The setup message about an [implied bound](#checking-the-receiver-lifetime)
comes from auditing the ordinary main proof. The supplemental driver
replaces that prototype before verification, checks the generated
inputs for assumptions and runs without `-allow_assume`. The ordinary
proof still uses that bound. The earlier reference, variance and
destructor qualifications remain.

The shared checkout run took **319.5 s**, with **591,296 KiB**
maximum child RSS. VeriFast checked **995 statements in abort mode**
and **1,042 with unwind**. The execution logs confirm both bodies,
public prototypes, full postcondition assertions, both clients, the
two uses of the conversion and the token checks before pop. Both
production snapshots matched byte for byte. Both refinement checks
passed and the incompatible push increment failed refinement.

The 54 proof controls comprise 28 existing body, prototype and wrapper
mutations, 15 changes to the lemmas and 11 changes to `round_trip`.
They check the first diagnostic and the selected function. Examples
include trying to use a token for `k` during conversion, claiming
storage outlives `k`, losing the receipt, opening with half the
required fraction, omitting either zero-sized conversion, reclaiming
the header early, skipping repayment and recovering the stale value.
The two expected failures when rebinding the elided lifetime are
separate from these controls.

### Recovering a hidden storage fraction

Run `VF_VEC_JOBS=8 bash repros/deposit.sh` from the proof directory.
The [previous client](#converting-a-closed-slot-loan) named the fraction
of storage explicitly throughout the loan. The new [lender](repros/deposit_return.rs)
keeps a right to repayment. The borrower gets the standard full borrow
of the inserted element. Neither side has to name the storage fraction
at the interface between them.

**What must stay connected.** Trading a fraction `q` of a caller's
lifetime token for a fraction `f` of the storage token produces a
permission to reverse that trade. Reversal requires the same `f`.
Simply putting `f` under an existential and opening it again leaves
the proof with a fresh witness. A reduced test using `fund` and
`repay` passed directly, then failed at `Cannot prove f0 = f` after
that change.

The [new predicates](repros/deposit.rs) use a fresh ghost cell with
value `f`. The lender's `claim` contains one half and the permission
to reverse the trade. The loan's `deposit` contains the other half
and the actual storage support. During conversion the second half
travels with the permission to close the typed slot. It never becomes
part of the returned reference. `redeem` opens the two halves for the
same cell, proves the amounts equal and returns the original `q`.
The proof is generic in the funding lifetime and amount. As before,
the caller supplies a fraction only for nonzero capacity, nonzero-sized
elements and storage without a static guarantee.

**Through an ordinary mutable reference.** The [safe Rust client](repros/deposit_client.rs)
`update` takes the single-reference view with ordinary storage and two
owned values. Its safety proof separates the first spare slot before
calling the body. Putting those ghost steps in the body before push
produced a dead cleanup diagnostic in unwind mode. Both checks retain
dead-code checking.

* On `Err`, the client returns both inputs and rejoins the spare range.
  The original vector, initialized prefix and owners are unchanged.
* After a successful push, `issue` takes the full successful state,
  including the original prefix, spare tail, inserted element and
  updated header. It borrows the state for a fresh local lifetime,
  retains the recovery right in `due` and gives the caller the ordinary
  reference loan. For expiring storage with bytes, `update` uses half
  its function token. The inclusion needed at that step follows from
  the function lifetime and `Vec_inv`.
* The client opens that reference for `mem::replace`, closes it and
  ends the lifetime. `collect` needs the dead lifetime token and
  `due`. It restores the same buffer, length `n + 1`, allocation,
  prefix, current last element with its owner and the exact spare tail.
  The client checks that the full function token has returned.
* If push unwinds, the slot loan has not started. The safety proof
  restores the header and joins the original spare storage. The
  compiler check finds one cleanup drop for the unused replacement.

There are two distinct value guarantees. The new client deliberately
uses ordinary reference contents, which can hold any later owned
value. Its contract returns ownership of the displaced element and
leaves one owned element in the new slot. Claiming that the recovered
element equals either input fails with those permissions alone. The
same run also checks `round_trip` and `keep_prefix` with a separate
record for the element value. They prove the displaced value equals
the input and pop returns the replacement. Both clients use the same
repayment and closed conversion lemmas.

**Where recovery stops.** The public prototype hides the cell identity
in `backing`. The controls `forgot` and `different` first package a
deposit that way, then reopen it. VeriFast cannot establish either
that the new witness names the same cell or that it records the same
amount as the lender's claim. As a separate diagnostic, opening
`<Vec<T, A>>.own` immediately after closing it in `supported_owner`,
then opening its backing and asserting equality of the old and new
tags, failed at `Cannot prove tag0 = tag`.

In the successful checks the right to
end the specific loan retains that connection. They do not prove
repayment after arbitrary replacement of a whole vector, or derive
storage support from every possible `&mut Vec<T, A>`.

The [driver](repros/deposit.py) checks both production bodies and safe
prototypes, the complete one-slot postcondition assertions, the nine
accessors and three clients. It verifies with no `-allow_assume`.
The existing fixed-parameter and conditional backing qualifications
apply to the public prototypes. The ordinary main proof still
uses the [implied bound](#checking-the-receiver-lifetime). The
variance, reference and destructor limitations are unchanged.

The first full run stopped at the driver's cleanup check. A doubled
escape in a regular expression missed the compiler's `drop(_3)` for
the unused replacement. After correction the driver requires exactly
one drop in a cleanup block, on the local identified by the debug
binding for `replacement`. The corrected check rejected four edited
MIR samples with a missing drop, a different local, a second drop or a
drop outside cleanup. Those driver checks are separate from the
VeriFast controls. The following measurements are for the rerun.

The shared checkout run took **394.0 s**, with **542,264 KiB**
maximum child RSS. VeriFast checked **1,099 statements in abort mode**
and **1,148 with unwind**. The execution traces visit the amount
agreement, both repayment paths and the token checks. The update
cleanup assertion runs only with unwind. Both production snapshots
matched byte for byte. The original declarations passed both
refinement checks. The compiler checks matched the selected methods,
push regions and client MIR. The incompatible increment failed
refinement as expected.

The 65 proof controls cover 28 earlier target and wrapper changes,
12 closed conversion and exact caller checks, 15 changes to the
repayment and lending lemmas and 10 changes to `update`. They check
the selected function and the first diagnostic. They include changing
a tag or amount, modifying a half-owned cell, using the vector or
deposit twice, premature or duplicate repayment, dropping the last
owner, omitting the lifetime end and omitting unwind reconstruction.
The two diagnostic checks for the elided lifetime run separately.

### Keeping the claim across both calls

Run `VF_VEC_JOBS=16 bash repros/prepaid.sh` from the proof directory.
In the [earlier exact client](#recovering-a-hidden-storage-fraction),
`round_trip` reserved storage after push and repaid it before pop.
In this [check](repros/prepaid.py) the lender makes one reservation
before the operation. Only the lender holds the claim. It can recover
the token even when either target unwinds.

**What crosses each call.** The safe function `scoped` starts with the
ordinary view containing a mutable Vec reference. It lends a child
to `inside`, which shortens it to its own call duration. The same
function entry rule as in the [earlier caller](#returning-the-ordinary-loan-and-both-values)
puts this duration within the type lifetime of `A`. The caller passes
half the token for that duration to the private [adapter](repros/prepaid.rs).
The adapter takes no element reference out of the call.

| Fraction of the call token | Checked use |
| --- | --- |
| `1/4` | Open the ordinary closed borrow. Closing it returns this fraction. |
| `1/8` | `prepare` can trade this fraction for storage. It keeps it unchanged if the vector is full, `T` has size zero or storage covers `'static`. |
| `1/8` | Pass to the exact client for the intersection of its receiver lifetime with a fresh local lifetime. It returns this fraction on every exit. |

For a vector with spare capacity, `prepare` uses `reserve` to create
a deposit and a matching claim. The predicate `retained` holds the
claim outside the call and also holds the unused fraction when
there is no trade. The predicate `permit` carries the deposit with
the same ghost cell identity. When the vector is full, `permit`
contains no storage and `retained` keeps the fraction. No numerical
limit on length or capacity is added.

The adapter calls `keep_prefix` with a mutable Vec reference and the
two inputs. This wrapper keeps the initialized prefix and spare tail
while `round_trip` calls both production methods. On success the
worker lends the deposit with the slot and uses
`mem::replace`. A separate ghost cell tracks the value as in the
[closed conversion](#converting-a-closed-slot-loan). Ending the loan
returns the deposit to the worker before pop. The worker's normal
and unwind contracts require `permit` at the original tag. The
worker can neither redeem it nor rely on its own function lifetime
to replace it. The target bodies and their functional requirements
are unchanged.

**Recovery.** The adapter's safety proof checks the original allocation,
buffer, length, base, capacity, prefix and element ownership, and checks
the whole spare list before `settle`. The trace must reach `settle`
and the assertion for the full incoming half token once in abort mode
and three times with unwind.

| Path | State before closing the ordinary loan |
| --- | --- |
| Full vector | The rejected input and unused replacement return in order. All spare storage is unchanged. |
| Successful operation | The displaced input and popped replacement return in order. The first spare slot holds the replacement bits. |
| Push unwind | The original header and spare range return after cleanup. |
| Pop unwind | Restore the shortened header and retire the last slot. Its bits are those of the replacement. The main proof's allowance for a leaked owner on this path still applies. |

The two normal cases share one call outcome in the adapter proof.
The worker checks the two branches separately. The second verification
pass uses the checked [interface](repros/scoped_entry.rsspec) to prove
that `scoped` returns the original mutable loan and both values. On
unwind it ends the child before giving back the parent. The driver
requires identical interface bytes, Rust text after erasing annotations
and printed MIR across passes. It also checks the calls, drops and MIR
against the original declarations. The sole call to `perform` uses
`V = Vec<T, A>`.

**Limit.** The lender retains a connection to one specific execution.
It never has to reopen an arbitrary returned `Vec.own` and guess the
deposit tag. The standalone safe prototypes of `round_trip` and
`keep_prefix` can instead obtain their permit from the existing public
backing and put it back on both exits. Those prototypes and the public
target prototypes retain the fixed parameter and conditional storage
requirements. The ordinary main proof still uses the [implied
bound](#checking-the-receiver-lifetime) for an escaping reference.
This supplemental run uses no `-allow_assume`. The variance,
reference and destructor qualifications remain.

The first run with eight workers caught an outdated diagnostic in
the inherited test that skips rejoining the spare range on unwind.
The new wrapper can first encounter a full vector. The empty slot
already covers the empty spare range, so the prototype leak check
reports an unconsumed `vec::saved_tail<T>`. The driver now requires
that precise error in the `keep_prefix` prototype. The mutation and
both proofs are unchanged. The rerun used 16 workers on the local
machine. Omitting `VF_VEC_JOBS` uses two workers.

The shared checkout run took **317.7 s**, with **539,296 KiB**
maximum child RSS. Both production snapshots matched byte for byte.
Both refinement checks passed with the original declarations and
the incompatible increment failed refinement. Independent tests of
the trace checks rejected 48 logs with one event removed at a time.

| VeriFast statements checked | Abort | Unwind |
| --- | ---: | ---: |
| Shared proofs and adapter implementation | 1,193 | 1,258 |
| Shared proofs and safe callers | 1,227 | 1,277 |

The 70 VeriFast controls include 24 target changes, seven earlier
client checks, 15 interface and caller checks and 24 new changes.
They require the expected first diagnostic and the relevant function.
Examples include discarding the permit only on push or pop unwind,
changing its tag, borrowing the entire available fraction, using
the lender's claim inside the worker, asking for a deposit at capacity
and redeeming twice. The four expected diagnostics for rebinding the
elided lifetime are separate from these controls.
Two workers interleaved their console output after checking their
respective diagnostics. A serial rerun with both external specifications
confirmed that `reference` violates the exact result contract and
`other` lacks the permission to write at the changed address.

### Returning the loan from push

Run `VF_VEC_JOBS=16 bash repros/handoff.sh` in the proof directory.
The [driver](repros/handoff.py) stages the original push signature,
the one-slot pop proof and the [external reservation](#keeping-the-claim-across-both-calls)
caller. The same safe Rust code pushes, uses `mem::replace` and pops.
Previously the caller received the written slot and then created a
loan. Here the last ghost step in push makes the loan. The caller has
no permission to read the header or slot directly on success.

**Which lifetime is checked.** The driver first identifies the
late-bound region with the [existing diagnostic](#original-elided-signature).
In each positive input the functional precondition explicitly requires
`loan` to equal that region. The public prototype proves equality to
the incoming full borrow. The exact caller passes its own receiver
lifetime in the ghost arguments. Changing just that argument to
`'static` fails in the caller at the new equality. The compiler checks
compare the production push region dump separately. They do not prove
that a particular ghost lifetime equals the region inferred at every
Rust call site.

**What crosses the boundary.** The [request and delivery predicates](repros/handoff.rs)
have two uses. A public call supplies the receiver closing permission,
the initialized prefix and its owners, the saved spare tail and a
deposit from the existing backing. These resources stay inside
`request` through the capacity check, offset calculation and write.
In the exact call the caller retains both ranges outside the method.
It supplies the adapter's deposit only when space is available. The
claim stays with the adapter. Neither use adds a runtime argument.

* At capacity the result is the original owned input. The method
  returns the unchanged request, header and empty spare range. On
  a modeled push unwind the same request comes back with the split
  header and original spare range. The public proof checks the full
  previous assertions on both paths.
* With room, push proves the same buffer, length `n + 1` and the
  address `p + n`. The public branch of `lend_slot` checks the full
  initialized prefix, owners, inserted cell and spare tail before
  closing the loan. The checked inverse must reassemble the original
  receiver predicate for any later owned value. Both branches use
  `activate_slot` and return an exclusive borrow of `current` plus
  the other half of the record identifying the inserted value.
* The public prototype uses `forget` to turn the tracked loan into
  an ordinary `&mut T` for the entire receiver lifetime. The inverse
  records the value left in the slot. There is no longer a separate
  right to the original value or the header.
* For the exact caller push creates a fresh lifetime and intersects
  it with the requested duration. The caller receives the fresh
  token and the end permission. It opens the loan with its share
  of the intersection, replaces the value and updates the record.
  Only after ending the loan can it recover the header, deposit and
  replacement. Pop returns that replacement. The adapter recovers
  its fraction on normal return and both modeled unwind paths.

An initial proof matched the fresh lifetime to the wrong live token.
The resulting diagnostic requested a borrow at the intersection
with `func_lft`. Packaging the fresh lifetime explicitly with its
token ties it to both the borrow and the end permission. An unrelated
token no longer matches.

The shared checkout run with 16 workers took **340.6 s**, with
**541,108 KiB** maximum child RSS. Both snapshots matched the
production sources byte for byte. Both refinements passed on the
original declarations. Refinement rejected the incompatible increment.
The two passes had identical executable Rust and printed MIR.

| VeriFast statements checked, including shared proofs | Abort | Unwind |
| --- | ---: | ---: |
| Adapter implementation | 1,144 | 1,210 |
| Safe callers | 1,176 | 1,227 |

The 69 VeriFast mutations include all nine requested implementation
changes, tests of both closing proofs, the loan lifetime and the
checked adapter interface. The tests require the expected diagnostic
in the relevant body or prototype. For example, using the slot before
opening the borrow lacks points-to permission. Recovering the header
twice lacks the second end token. Skipping the spare split now fails
at the missing `saved_tail` permission when preparing the request.
The four elided-region diagnostics and the negative refinement are
separate. Removing one event at a time from the four development
traces triggered all 100 expected trace-check failures. The source
inputs for these traces matched the checkout run after normalizing
line endings.

As a separate compiler check, I took the same caller with both
original production modules. With `rustc +nightly-2026-09-25` and the
same MIR arguments, it compiled in both modes. In isolated copies I
inserted `let _overlap = x.pop();` immediately before the call to
`core::mem::replace(slot, replacement)`. Rustc reported E0499 for the
overlapping mutable borrow. Using `x.len()` there instead gave E0502
for an overlapping shared borrow. Both diagnostics identified push as
the first borrow and replace as its later use in both modes.

**Scope.** The exact loan escapes push and ends within the caller.
The ordinary outer loan can be returned. The public prototype still
uses the fixed-parameter harness and storage support for expiring
allocations with bytes. This check uses no `-allow_assume`. It does
not supply the [missing allocator bound](#checking-the-receiver-lifetime)
for arbitrary ordinary receivers. The aliasing, variance and
[destructor unwind](#destructor-unwind-coverage) limits remain.
The independent `update` caller stays in `deposit.sh` and `prepaid.sh`.

### One slot contract for both callers

Run `bash repros/segment.sh` in the proof directory. This supplemental
check uses two workers by default. The recorded run used `/var/tmp`
for space and 16 workers. The [driver](repros/segment.py) builds on
[direct slot delivery](#returning-the-loan-from-push). It removes the
choice of caller from the functional push contract. Both callers now
give push the header, zero or one spare slot, the input owner and
the same [request](repros/segment.rs). Even after opening that request,
`lend_slot` has no access to the prefix, its owners, the saved spare
tail or the permission to end the loan.

**Before the call.** The request names the receiver lifetime `r`,
a slot lifetime `k` included in `r`, and a fraction `q`. The driver
checks the same equality between `r` and the elided push region as
in the preceding proof. Each lender uses `start` to open a borrow of
`segment`. The segment tracks the header and at most one element.
A ghost cell records `none` before insertion and `some(item)` afterwards.
The record carries no element ownership. Agreement of its two halves
identifies the state when opening the segment. The request keeps
the closing permission and the permit for storage, which is empty
at capacity.

* The public prototype uses `narrow` with `k == r` before `call()`.
  A checked inverse keeps the prefix, its owners and the saved spare
  tail. At capacity it also keeps the deposit. On cancellation the
  inverse joins the spare ranges and proves the original state. After
  insertion it must accept any later owned element, append it to the
  original prefix, recover all owners and prove the exact remaining
  spare range. Both paths recover the original buffer and backing.
* The [exact caller](repros/segment_client.rs) uses `begin_child` to
  intersect `r` with a fresh local lifetime before push. It keeps
  the unused local fraction and the unique end permission in `child`.
  Push never creates that lifetime or receives the end permission.

**What push returns.** On success `lend_slot` records the input,
checks the new length and unchanged buffer, closes the segment around
the marked slot and deposit, and calls `activate_slot` once. It
returns the exclusive loan at `p + n`, the fraction of `k` and half
the record. The public prototype uses `forget` to deliver an ordinary
`&mut T` for the entire receiver lifetime. The inverse records whatever
owned value the borrower leaves there.

The exact caller opens the returned loan, replaces the input and
updates the record. Only after returning its share and ending the
local lifetime can `recover_child` reclaim the segment. The two
halves now identify the replacement, which pop returns. At capacity
push returns the input and the unchanged request. On a modeled
push unwind the caller first restores the split header. In either
case `cancel` closes the unchanged segment with `none` and returns
the fraction. It discards the closed handle while preserving the
lender's end permission. The adapter recovers its storage fraction
on normal return and both modeled unwind paths.

The shared checkout run with 16 workers took **348.8 s**, with
**562,472 KiB** maximum child RSS. Both snapshots matched the
production sources byte for byte. Both refinements passed on the
original declarations. Refinement rejected the incompatible increment.
The two passes had identical executable Rust and printed MIR.

| VeriFast statements checked, including shared proofs | Abort | Unwind |
| --- | ---: | ---: |
| Adapter implementation | 1,156 | 1,221 |
| Safe callers | 1,189 | 1,237 |

The runner checks both target bodies, their public prototype checks,
nine accessors and the new lemmas in both passes. In a separate
test, deleting individual selected events from the four development
logs caused all 154 altered logs to fail the visit checks.

All 79 isolated VeriFast controls failed at the expected obligations.
These include the nine requested changes to executable code, attempts
to take either range or the end permission inside `lend_slot`, stale
records, duplicate access, a longer lifetime and missing cleanup.
Omitting `join_spare` leaves `saved_tail` in the inverse. Simply
removing the instruction that closes `saved` still lets VeriFast
close that predicate automatically. The control instead gives up
the unused local fraction and fails for the missing token.

This check runs without `-allow_assume`. The scoped adapter starts
from ordinary borrowed storage. The standalone public push proof
still needs conditional backing for expiring, nonempty allocations
of nonzero-sized elements. The original covariance, general aliasing
and implicit destructor unwind limitations remain. This supplemental
check leaves the integrated suite and production Rust unchanged.

### Returning the ordinary loan in one pass

Run `bash repros/scoped_slot.sh` in the proof directory. This
supplemental suite uses two workers by default. The [driver](repros/scoped_slot.py)
checks both target bodies, their public prototypes, all nine
accessors, `round_trip` and `keep_prefix` together in one positive
VeriFast run per panic mode. It needs no `perform` interface,
pointer cast or second caller pass. As before, the runner uses
a separate failing input to identify the elided lifetime.

**What the caller gets back.** The safe `keep_prefix` takes a
transparent `Loan` containing an existing mutable reference. Its
ordinary contents consist of the header, buffer, initialized prefix
and owners, and spare array. No extra storage token is stored in
that view. It returns the same reference in the view together with
the original input and `Some(replacement)`. On a full vector the
input was rejected and the replacement remains unused. With room
the input comes from `mem::replace` and the replacement comes from
pop. Both paths check the exact prefix, owners, buffer, length and
remaining spare array before returning the view.

**Which lifetime is used.** The lender intersects the incoming
lifetime with a fresh local lifetime to obtain `k0`. It keeps half
its child fraction and opens the segment with the other half. The
request fixes the slot duration to the receiver duration of this
call. In the [worker](repros/scoped_slot.rs) the ghost declaration
`let_lft 's = k0` names the child for the push call. The functional
precondition equates the requested lifetime to the original elided
region. Substituting the parent, `'static` or `func_lft` fails at
this equality. VeriFast temporarily retains part of the live token
when introducing a local lifetime name. The worker has to exit the
block to recover the whole fraction before ending the child.

**What the method can access.** The one-slot input no longer
includes the [previous deposit](#one-slot-contract-for-both-callers).
The public prototype holds a separate closed loan of conditional
storage support. The functional push contract needs the header,
zero or one spare slot, the input owner and the closing permission
with its ghost record. Push still proves storage access for its
own write. It returns a tracked exclusive loan of the initialized
slot. Its typed storage remains indexed by the allocation lifetime.
Both the public proof and the worker then call `activate_slot`.

**One permission for both callers.** The [slot rules](repros/scoped_slot.rs)
give `active_slot` the exclusive loan, half of the record identifying
the value and evidence that the slot can be accessed for the entire
requested lifetime. The public proof gets storage support from the
conditional receiver. The exact worker constructs it after `Ok`.

| Storage after insertion | Evidence checked for the worker |
| --- | --- |
| Zero-sized `T` | No storage token is needed. The access proof moves the empty byte representation to the child lifetime and back, preserving the typed value and owner. |
| Nonzero-sized `T` with static storage | The static lifetime rule and transitivity give the bound. The worker retains its full call token. |
| Other nonzero-sized `T` | The worker proves its function lifetime fits in the allocation via the allocator invariant. It lends half its call token for `k0`. A fractional borrow proves that `k0` fits in that duration and hence in the allocation. |

`as_reference` consumes the permission, accepts any future owned value
in its inverse and gives the ordinary exclusive borrow for the same
duration. The public prototype uses that borrow to close the returned
`&mut T` and `Result`. For the exact caller, `access_slot` instead
uses half the available fraction of `k0` to open the tracked loan.
It trades the other half for access to the typed slot. The two
record halves identify the supplied value. `release_slot` closes the
storage with the replacement, repays the trade, updates the record
and returns the whole fraction and updated permission. None of these
three lemmas has an allocator parameter or requires the call token.
The worker keeps half the updated record for recovery.

Ending the child recovers the header and replacement. The same death
token lets the worker recover the storage support. It proves it has
its entire call token before pop. No storage trade spans either method
call. At capacity there is no support loan. On push unwind the
prototype restores the split header before cancellation. On pop
unwind the child is already closed and the existing shortened vector
proof applies, including its allowance for a leaked retired element.

**Cleanup and compiler checks.** An uninitialized result crossing
the lifetime block caused a dead cleanup diagnostic. With an
`Option<Result<&mut T, T>>`, the verifier could not match the
placeholder lifetime in the implicit drop of `None`. Moving both
owned inputs into options before the first ghost command and keeping
the slot inside the block passed with dead-code checks enabled.
Every unwrap has a known `Some`. The MIR check follows all four
unwind cleanup drops. Push cleanup drops the output, pending input
and original input options. Only the pending option is populated.
Pop cleanup drops the displaced element before the three empty
options. The existing [implicit destructor limitation](#destructor-unwind-coverage)
still applies.

The [region checks](repros/caller_regions.py) compare the pinned
compiler's borrow dumps for both callers on the original and fixed
declarations, normalizing local definition numbers. They trace the
reborrow of the receiver through the `Ok` projection and the argument
to `mem::replace`. The push loan covers replacement and its inferred
region is disjoint from the pop reborrow. The outer caller returns
the original signature lifetime after its child use ends. These
checks corroborate the order and scope of the Rust borrows. They
do not establish a general translation from rustc regions to
VeriFast lifetime terms.

The shared checkout run with 16 workers took **298.4 s**, with
**558,144 KiB** maximum child RSS. VeriFast checked **1,103**
statements in abort mode and **1,153** in unwind mode. Both snapshots
matched the production sources byte for byte. Both refinements passed
on the original declarations and the incompatible increment failed
refinement.

All 77 isolated VeriFast controls failed at the expected obligations.
These include the nine requested executable mutations, attempts to
take either array range or the end permission inside `lend_slot`,
missing spare capacity on restoration, incorrect durations and loss
of the parent loan. The new controls distinguish three failure modes.

* A second access first failed for lack of a token. Holding out half
  of the available fraction and restoring it after the first opening
  still leaves `active_slot` missing. Converting to the ordinary
  reference after that opening fails for the same reason. Conversely,
  the public conversion leaves no permission for tracked access.
* Returning the support early lacks `lifetime_dead_token(k0)`. Skipping
  the return leaves the support predicate missing. Omitting the inner
  trade repayment prevents reconstruction of the reference fraction.
* On expiring storage for a nonzero-sized element, asking for coverage
  of the original parent lifetime still fails. Removing the conversion
  in either direction for a zero-sized cell also fails.

The worker's executable tokens and printed MIR matched the previous
version in both modes. Its access proof changed only through annotations.
The suite inserts `x.pop()` and `x.len()` immediately before replacement
in separate copies using the production modules. Rustc reported E0499
and E0502 respectively in both modes. In a separate audit the comparison
routines rejected 226 individual proof event omissions, 46
altered borrow dumps and 14 altered drop instructions.

This is a scoped result without `-allow_assume`. The worker controls
when the child ends. An arbitrary escaping reference can outlive the
worker. The public prototype still uses the fixed parameters and
conditional backing. The [full diagnostics](#pinned-release-probes)
ran again on 2026-12-22 in 109.587 s alongside this suite. From the
repository root the command was `TMPDIR=/var/tmp bash verifast-proofs/alloc/vec/mod.rs/repros/obligations.sh`.
Replacing the ordinary assumption with an assertion again failed
at `lifetime_inclusion('a, lft_of_type::<A>())`. The two covariance
probes still failed at element size equality and identity of the
length upcast. General covariance and Rust aliasing remain open.
No production code or integrated CI step changed for this check.

### Reborrowing the slot for replacement

Run `bash repros/paired_slot.sh` here after setup. This supplemental
[driver](repros/paired_slot.py) checks both production bodies and
public prototypes, the nine accessors and the two safe Rust callers
in a single positive VeriFast invocation per panic mode. It reuses
the [one-pass caller](#returning-the-ordinary-loan-in-one-pass)
and [closed slot conversion](repros/closed_slot.rs).

**Why repeat this proof.** The earlier caller lent half its function
token to the child and obtained a lifetime inclusion from the fractional
borrow. That proof had to recover the fraction at the child's end.
Here the caller returns the fraction while the child is still live.
The driver checks that the generated Vec and client contain no
`frac_borrow_lft_incl`, `full_borrow_into_frac` call or
`full_borrow_at_lft_to_full_borrow`. The new proof does not need
a fact saying that the child outlives or is outlived by storage.
It still uses the function lifetime to access storage during each
method and, when needed, to fund the short reborrow.

**What push returns.** The [request](repros/paired_slot.rs) carries
an arbitrary predicate `E`. Push can move the resource with the
borrowed segment. It has no description of the resource from which
to extract a storage permission. The segment still holds the header,
zero or one slot and half the value record. The original lender keeps
the initialized prefix and owners, the remaining spare slots and
the permission to end the loan.

* On success the method returns a closed exclusive loan of the marked
  slot at `p + n` paired with `E`. The duration equals the elided
  push region. The inverse takes the same resource and any later
  owned element. It restores the segment with the increased length.
* Rejection returns the unchanged request and original owned input.
  A modeled push unwind also returns the request. After restoring
  the split header the caller can cancel it. The exact caller has
  incurred no storage debt in either case.

**How the two callers use the loan.** The public prototype chooses
`E` to be the storage support already in the receiver. It applies
`activate_slot` directly for the receiver lifetime. The worker
chooses `True`, which carries no permission. It obtains support
only on success, after opening the returned slot. Both callers use
the tracked branch of the same conversion. Its checked forward
implication opens the typed cell and separates a receipt. The reverse
implication must accept an arbitrary new owned element, restore the
typed cell and recover the same fraction. The public prototype uses
`forget` to hand out an ordinary `&mut T` and retain no access to the
record. The exact caller retains half the record to check the value.

| Worker step | Checked resource |
| --- | --- |
| Push | The lifetime `k0` intersects the incoming receiver with a fresh local lifetime. The public method gives the worker one exclusive loan for `k0`. |
| Prepare replacement | Half the available `k0` fraction opens that loan. The other half combines with a second fresh lifetime to form `j`. The marked slot and support are borrowed together for `j`. |
| Replace | The local name `'u` denotes `j` at the call. Half of the available `j` token opens the marked cell. Agreement of the two record halves identifies the displaced input. |
| End the reborrow | The worker records the replacement, closes the cell, ends the second lifetime and recovers the paired resources. Repayment restores the whole function token before closing the original loan. |
| Pop | Ending the first local lifetime restores the header and the exact replacement. Pop returns that value. The caller restores the original prefix, owners, buffer and length. Only the first spare slot may have changed. |

Nonempty storage of nonzero-sized elements needs a storage fraction.
If static backing is known, `fund` obtains it from a persistent
static token. Otherwise it trades half the function token using the
allocator invariant. There is no storage token to supply for zero-sized
elements. The proof moves their empty byte representation to the
static lifetime and back while maintaining the owner and record.
The earlier qualification about a possible leak of the retired
element on a modeled pop unwind remains.

**Compiler and verifier checks.** An initial block expression failed
because the pinned exporter inserted a ghost command after its tail
expression. Moving the assignment to the output option inside the
block fixed the compilation error. The printed worker MIR then
matched the previous implementation in both modes. The [region
checks](repros/caller_regions.py) require the replacement reborrow
to be properly contained in the push reborrow and disjoint from pop.
The pinned `mem::replace` contract uses the points-to permission.
Its lifetime parameter alone does not enforce this relationship.
The ghost proof and the compiler checks supply complementary evidence.

The shared checkout run with 16 workers took **301.5 s**, with
**557,092 KiB** maximum child RSS. VeriFast checked **1,130**
statements in abort mode and **1,179** in unwind mode. Both snapshots
matched the production sources byte for byte. Both refinements passed
on the original declarations and the incompatible increment failed
refinement.

All 94 isolated VeriFast controls failed at the expected obligations,
including the nine requested changes to executable code. Removing,
duplicating or extracting the opaque resource failed. A second opening
with a spare token lacked the full borrow. Recovering storage early or
twice, forgetting to update the value, and substituting the outer
lifetime for the reborrow also failed. Rustc rejected a simultaneous
pop (E0499) and len (E0502) just before replacement in both panic
modes.

The shared runner changes reproduced the staged Vec, RawVec, client
and crate root bytes for all six earlier segment and one-pass inputs.
Their saved proof traces passed the updated checks. A separate audit
rejected 248 missing proof events, 48 changed compiler borrow dumps
and 14 changed drop instructions for the new proof.

This result uses the fixed-parameter public harness and does not
derive the backing of an arbitrary escaping reference from ordinary
`&mut Vec<T, A>`. The ordinary main proof retains its one implied
allocator premise. The supplemental verification runs without
`-allow_assume`. The existing covariance, aliasing and implicit
destructor limitations apply.

## Implementation log and review context

1. Read the [rules](../../../../doc/src/general-rules.md), [challenge](../../../../doc/src/challenges/0023-vec-pt1.md),
   [tracking thread](https://github.com/model-checking/verify-rust-std/issues/284),
   [VeriFast guide](../../../../doc/src/tools/verifast.md), CI and proof scripts.
   The criteria require every specified function, unbounded sizes and generic
   types, and rule out dangling/misaligned accesses, uninitialized reads,
   mutation of immutable bytes and invalid values. Use an accepted tool, run
   automatically, preserve runtime logic and credit reused work.
2. [LinkedList #238](https://github.com/model-checking/verify-rust-std/pull/238)
   motivated source agreement, executable refinement, failure propagation and
   explicit tool limitations. [RawVec #422](https://github.com/model-checking/verify-rust-std/pull/422)
   distinguishes functional verification from safe type interpretation of private
   methods. Reproduced that baseline before implementing Vec.
3. [#561](https://github.com/model-checking/verify-rust-std/pull/561) reports a
   draft with unfinished assumptions and a custom tool build. Reviews of
   [#569](https://github.com/model-checking/verify-rust-std/pull/569) and
   [#692](https://github.com/model-checking/verify-rust-std/pull/692) reject
   fixed lengths or unwinding bounds for required functions. The evolving
   [#598](https://github.com/model-checking/verify-rust-std/pull/598) review
   shows why body identity, reachable guards and substantive postconditions
   need independent checks. [#804](https://github.com/model-checking/verify-rust-std/pull/804)
   reports hybrid coverage including many concrete Kani shapes. Neither
   [the immutable-byte discussion](https://github.com/model-checking/verify-rust-std/issues/733)
   nor [the generic-type discussion](https://github.com/model-checking/verify-rust-std/issues/734)
   is treated as permission to relax the written criteria. These observations
   concern the review history, not a fresh verification of other branches.
4. Audited the [upstream Vec](https://github.com/verifast/verifast/blob/26.10/tests/rust/safe_abstraction/vec/verified/vec/mod.rs)
   and [RawVec](https://github.com/verifast/verifast/blob/26.10/tests/rust/safe_abstraction/vec/verified/raw_vec/mod.rs)
   proofs. Reused the allocation, array and element ownership structure, length
   bounds, Send transport and accessor proof patterns. `set_len` separates
   metadata from storage obligations. `truncate` and `swap_remove` illustrate
   splitting and rejoining prefixes. Their unrelated Drop and panic reasoning
   is outside this proof. Excluded the unfinished variance lemmas, assumed
   panic path in `swap_remove`, and the unproved element and allocator lifetime
   step in upstream `Vec_share_full`. Replaced that share with a checked read-only
   header interface. Neither target uses `assume_correct`. No local `assume(false)` is used.
5. Developed `pop` first, then the write and returned-borrow proof. Read-only
   reborrows needed distinct initialization/end points. Splitting the final slot
   and tracking the prefix separately made the inverse borrow conversion work
   for any replacement. Derived alignment for the write by induction. Exercised
   the clients and built a zero-byte storage witness. Ran all checks on full
   staged modules. A deliberately stale temporary snapshot exited 1. A separate
   temporary Git repository confirmed a no-op update and propagation of a clean
   library edit by `update.sh`.
6. Continued with the allocator-lifetime and variance gaps. The allocator
   interpretation supplies no lifetime-token fraction to turn into a borrow
   inclusion. Requiring one in every vector would strengthen the invariant.
   In a reduced harness, replacing the ghost assumption with an assertion failed
   exactly at the push prototype's lifetime inclusion. The compiler witness
   now checks the Rust bound inside the covariant method.
   Replacing the existing marker by `PhantomData<(T, fn(T, A))>` lost the pinned
   translator's `Send` inference for `T`. The proof retains the separate marker.
7. Replaced the earlier abort-only result with a second checked pass. Reorganized
   the pointer accessors so the cast returns the header resource on unwind,
   factored the reverse-order loan cleanup into `restore_header`, and proved
   both unwind postconditions. A missing `thread_token` diagnostic exposed the
   drop of the pending push value. The generic client contracts now carry the
   token where needed. The two cleanup mutations exercise the new reasoning.
8. Separated functional verification from the type-wide rules. A first
   covariant experiment checked 388 statements, with the original constant
   inline, without `-allow_assume`. Compared all pairs of methods and checked
   refinement of the additional private methods. The final runs also check the
   extracted scalar function in abort mode. The `unchanged_slot` negative test
   now exercises the inverse independently of the functional clients.
9. Replaced the previous import of all of `len` with an import of only the
   scalar result. A standalone experiment confirmed that the unmodified
   refinement checker inlines the generic helper. The external header cannot
   resolve `std::mem::MAX_SLICE_LEN` as a fixpoint. Expressing the proved
   formula using the built-in size operator works in the header and in the
   source. The strict comparison mutant tests the actual bound on unwind.

10. Implemented the borrowed view on the original declarations. A first
    version bound the returned Result before matching it. The unwind check
    reported dead code in the cleanup. Matching the call directly, opening
    the receiver in the prototype proof and splitting the slot in the success
    branch lets VeriFast check both exits. The final view stores an ordinary
    mutable reference. The [pinned Send analysis](https://github.com/verifast/verifast/blob/26.10/src/rust_frontend/vf_mir_translator/vf_mir_translator.ml#L6545-L6556)
    follows `PhantomData` but misses the parameter dependencies of a reference.
    Two markers on the view expose them. The public harness and the view
    share the recursive proof of `send_elements`.
11. Constructed a loan from a full borrow in `from_borrow` and used it in
    `use_loan`. Intersecting the fresh lifetime with `func_lft` gives
    `replace_then_pop` both a proof of the required outlives relation and
    a lifetime it can end locally. In a separate diagnostic run, inserting
    `//@ assert lifetime_inclusion(local, lft_of_type::<A>()) == true;`
    just after `begin_lifetime()` in the staged `body_proof/loans.rs` failed
    at that assertion. The fresh lifetime alone does not give the needed
    bound. The two early-access mutants test that ending the loan is necessary.
    Recovering a full vector hides the value identities, so the exact-value
    client remains a separate check.

12. Adapted the lifetime token argument from the pinned
    [Rc example](https://github.com/verifast/verifast/blob/26.10/tests/rust/safe_abstraction/rc.rs#L76-L132).
    The additional public proof splits the token from the returned slot.
    `token_then_pop` uses a fresh lifetime without the earlier intersection
    and returns the borrowed token on both exits. Kept the standard
    interpretation in its own mandatory run to expose the remaining gap.
13. Separated allocator transport, element ownership and storage conversion.
    Typed ownership moves using the existing prelude. The byte decoding
    test records why equal layout and ownership alone are insufficient.
14. Checked a direct safe caller with an existing receiver loan, following
    the [tree visitor](https://github.com/verifast/verifast/blob/26.10/tests/rust/safe_abstraction/tree.rs#L238-L254)
    for arbitrary fractions. The [pinned prelude](https://github.com/verifast/verifast/blob/26.10/bin/rust/prelude.rsspec#L30-L42)
    lacks a closing lemma for two-field tuple ownership. A test-only
    `Returned` struct with public fields gets structural ownership.
    Initial ghost steps before push produced a dead-code diagnostic in
    the unwind check. Moving the reborrow setup into the caller's
    `safety_proof` left push as the first operation and let VeriFast check
    cleanup without disabling dead-code checks. The functional contract
    distinguishes the whole header on push unwind from the split header
    on pop unwind. The scoped version also carries the lifetime token out
    of the opened receiver and back through unwind.

15. Tested a separately named outer lifetime. An owning wrapper around
    the covariant vector required Drop and by-value ownership transport
    obligations, including the unresolved field upcast. Reusing the existing
    `Loan` kept the physical vector and its type declarations unchanged.
    A separate lending call before push caused an unreachable cleanup
    diagnostic. Splitting the view in `open_view` before the body call
    keeps the pointer readable and lets Rust form the child directly.
    VeriFast checks recovery on both normal branches and unwind.
16. The first client tried to end the shorter loan inside its `let_lft`
    block. The [pinned verifier](https://github.com/verifast/verifast/blob/26.10/src/verifast.ml#L2630-L2663)
    temporarily holds half the token there. Moving recovery outside the
    block restores the fraction needed to end the loan. A separate generic
    helper keeps the lifetime named while constructing the view. The two
    safe clients share [`Returned`](returned.rs) for structural ownership.
17. Factored out `retire_last` for the modeled pop unwind. Inlining the
    split after push gave a missing spare array chunk for the compound
    length `n + 1`. A separate proof over any positive length up to
    capacity establishes the exact shorter prefix and the spare slot
    containing the last bits. The two public callers, `Loan::pop` and the
    Vec prototype now use the same checked lemma.
18. Replaced the earlier permission-based `round_trip` harness with safe
    Rust. The abstract slot borrow hides the value when it closes. Keeping
    half a ghost cell with the lender and half inside the slot lets the
    proof track the change without copying `T` or retaining access to the
    vector. Both header fields are proved equal individually. The covariant
    copy checks the same body obligations without the generated prototype.
    An initial test referenced an out-of-scope Rust local. The corrected
    control asserts `Some(value)` using the original input and requires a
    failed equality. Separate driver tests removed the body, return and
    prototype events from focused logs. Each missing event stopped the
    check. Adding one byte to either temporary library input also stopped
    staging at the source identity check.
19. Unified the push prototype and the direct caller. The former inline
    inverse now lives in `lend_slot`. The caller no longer needs a second
    slot lifetime or its own reconstruction of the array. `finish_receiver`
    handles the exits without an inserted slot.
20. The first inline trade in the scoped caller failed at
    `close lifetime_token_(part, ka)()` because the receiver already held a
    fraction at the same lifetime. Isolating the new trade and its inverse
    in checked lemmas keeps the temporary fraction separate. An attempt
    to move the trade into the generated push prototype found no
    `func_lft` variable there. The small example isolates the independent
    repayment problem even where the function lifetime is available.
21. Running the command from PowerShell in a non-login WSL shell exposed
    `rustc: not found` even with rustup installed. The [Vec launchers](toolchain.sh)
    now look for the local rustup proxies when they are missing from `PATH`.
    Confirmed the proxy fallback, an explicit `CARGO_HOME` and failure
    propagation with a missing toolchain. The launchers keep both release pins.
22. Checked the required fieldwise results under explicit layout,
    header and byte conditions. Separated the empty prefix to remove its
    decoder requirement and opened source ownership during each nonempty
    decoding step. A first recursive proof failed the termination check.
    Putting the array first in the precondition makes its structurally
    smaller tail visible to VeriFast.
23. Used the shared allocator rules for an actual Rust lifetime coercion
    and carried storage through the call by framing. The composed caller
    first failed to match the local header fields against the whole
    receiver. `close_points_to` before the call and `open_points_to` after
    it connect those resources without changing executable code.
24. Introduced an invariant lifetime parameter for the allocator in
    a temporary Vec. Leaving the type index implicit gave `'static` in
    callers. Explicit ghost type arguments identify the same index on
    both sides of each call. The original methods and their contracts
    remain in the main checks. The public indexed prototypes now use
    transitivity, and a generic ownership witness supplies the pure
    condition by reflexivity.
25. Constructed a vector from arbitrary valid owned parts, ran the safe
    client, checked restoration and handed the value to `drop` in abort
    mode. The separate unwind probe records the remaining split-header
    cleanup obligation in the caller.
26. Separated construction, dropping the vector with a pending result,
    and restoration of the split header. The safe prototype can supply
    the exact inputs of the new recovery lemma. An independent Rust call
    to `drop_in_place` consumes its result. The small header test isolates
    when the caller can close ownership. No new trusted contract is used.
27. Moved recovery to a checked provider interface. A direct tail return
    did not keep a distinct pending local in MIR. Naming the result and
    explicitly dropping the vector exposed both cleanup drops. A wrapper
    around the pair avoids naming the standard Option enum in the extra
    crate header. The scope for the allocator index uses input and output
    storage to avoid dead cleanup blocks generated around ghost commands.
28. Opened the whole allocation for one call. The direct pop proof initially
    failed at alignment because the lifetime-specific points-to lemma was
    gone. Reused the prefix alignment induction. Both public method proofs
    now work on direct arrays. Retaining the first answer in a local exposed
    the two cleanup paths needed to check reuse of the borrowed vector.
29. Kept the allocation lifetime on the returned slot. Early versions
    using a separate ghost scope around replacement or a `let_lft` block
    before the call left dead cleanup blocks in unwind mode. The closing
    token already carries the child lifetime. Binding that lifetime in
    the contract and performing the conversion in the success branch of
    the actual call allowed both modes to pass with dead-code checks on.
    The client shortens the permission while the Rust reference keeps
    its original signature.
30. Separated the case where the inserted element has no bytes. Opening
    its typed storage proves what the empty byte sequence decodes to.
    Moving just that permission under the loan and carrying `<T>.own`
    separately removed the allocator premise from the zero-sized case in
    the public prototype and the borrowed view. Updated the two tests
    that now fail on a disjunction and added eight checks of this argument.
    The original `missing_inclusion` mutation left a full token borrow
    unused on the new zero-sized path. Preserving the fractional conversion
    lets the test reach the missing inclusion on the nonzero path.

31. Moved the lifetime argument for a nonzero-sized slot to the actual
    allocation. Proved inclusion for static storage using the persistent
    token and isolated the missing fact for `Global`. The covariant view
    now preserves a lifetime chosen by the lender. Tested direct use of
    the allocation lifetime and added five independent failure checks.

32. Derived the shared allocator permission from a real vector field
    and localized the type interpretation to the coercion proof. Checked
    both lifetime conversions in both modes and the return of the original
    buffer and allocator with abort. Proved shorter reference permissions
    for an arbitrary initialized prefix. Isolated the missing size,
    alignment and byte decoding equations for the same Rust coercion.

33. Guarded the temporary vector before the round trip. Checked the
    split header recovery in the provider and restored the source
    through its safe caller in a second crate. Kept dead-code checks
    enabled and tested the two pending input drops. Added eight
    failures covering both sides of the interface.

34. Moved the conversion into a safe wrapper with a caller-proved
    lifetime witness. Checked the ordinary reference at return and
    replacement through it in a second safe function. A first version
    left dead cleanup blocks for the input and result. Moving each
    through its own initialized wrapper preserved the live cleanup
    for the replacement. Added four proof and three rustc failures.

35. Lent the vector to `receive` and recovered it before pop. Reserving
    a fraction for `let_lft` allowed the child to end on unwind as well.
    The covariant call needed a checked adapter. A second proof now
    checks the exact values through the same compiled bodies. Added eight
    failures covering recovery, implicit drop and value tracking.

36. Moved the reference conversion into the public body under a ghost
    choice. Splitting the scoped token before the call lets one checked
    implementation support the reference and exact value proofs. The
    caller uses the intersection of two lifetimes without a separate
    witness. Added eight negative proofs and a compiler overlap control.
    The [earlier wrapper](#returning-the-protected-slot) now reuses the
    ordinary view and slot inverse from this proof.

37. Checked the ordinary receiver conversion in both directions for an
    arbitrary lifetime. Push now opens the closed borrow in the
    [supplemental proof](#calling-with-a-closed-borrow). Choosing the access
    lifetime after success removed the temporary input `Option` from the
    caller. Shared unwind lemmas recover the parent in both failure states.
    The client also passed against the checked push copy with the public
    prototype omitted. Replacing the prototype's conditional assumption
    with an assertion still failed at the allocator inclusion.

38. Kept the exact allocator fraction under the closed borrow until
    push split it off. The [forwarder](#forwarding-the-reference) can now
    return an ordinary reference for its whole input lifetime. Letting
    the raw `Result` leave the `let_lft` block produced dead cleanup
    code. Matching inside the block and moving the owned values through
    local `Option` values allowed both panic modes to pass. Two token
    trades let the external caller supply the required fractions from
    its call token. Both trades are repaid on both exits.

39. Separated the vector loan from the returned reference lifetime in
    the [single-crate check](#forwarding-in-one-crate). Choosing the call
    lifetime inside `exchange` removed the need for a token trade and
    an external caller specification. Initializing the local output to
    `None` resolved the dead cleanup diagnostic. The named adapter also
    worked on the covariant declarations. Requesting the entire incoming
    lifetime still failed at the allocator inclusion.

40. Tied the [extra lifetime permission](#conditional-storage-support)
    to the allocation. The public inverse accepts any duration covered
    by storage. A caller supplies part of its call token only after a
    successful push and reclaims it before pop. Both view proofs run
    on the same Rust body. Explicit zero-size reasoning exposed a
    reversed join in the new proof. Separating the prefix while building
    the singleton made its logical position unambiguous.

41. Moved the round trip into a [test owner's destructor](#single-crate-destructor-client).
    Its generated prototype allows recovery before field cleanup. Closing
    the answer at the return sites made all cleanup paths checkable.
    The indexed baseline initially imported a helper absent from production.
    Qualifying the helper inside `len` lets the checker compare all six
    indexed methods to their unannotated bodies in both panic modes.

42. Checked a [returning caller](#returning-both-values-in-one-crate)
    using a single Rust crate. Local calls use the definition's split
    postcondition, so the first pass checks a separate prototype that
    restores ownership. The second pass uses that prototype for implicit
    cleanup. A generic by-value helper resolved the remaining padding
    error when freeing the local. Both transfer witnesses are identities
    at the actual vector type. Explicitly checking the two outcomes of
    `unpack` kept the dead-code checks enabled.

43. Checked a [temporary allocator loan](#lending-from-an-ordinary-borrow-twice)
    twice in one Rust crate. The prototype check has no `func_lft` in
    scope. The body of `borrow_once` does. It lends half that token to an
    adapter and gets the half back on both exits. Moving the two arguments
    together and separating the drop of the answer kept the dead-code
    checks enabled. Step 46 changes this to an explicit call.
    The full incoming allocator bound still
    fails in the caller although rustc accepts it at the same site.

44. Checked [direct calls](#direct-calls-with-cleanup) after moving the
    restoration proof to the safe round trip itself. A transparent
    answer allows the imported signature to avoid naming `Option`. The
    constructor can now use the same Rust statements in two crates.
    The repeated callers return the vector and both owned answers.
    Removing the vector owner on successful return breaks reuse.
    Removing it on unwind breaks implicit drop.

45. Moved the [exclusive loan](#tracking-the-inserted-value-through-one-loan)
    into push itself. The public conversion and the exact clients now
    consume the same postcondition in this proof. A second exchange
    checks that the record changes and the slot holds the new owner.
    Ordinary clients pass using a private push with explicit preconditions.
    Trying to extend local access to the incoming lifetime still fails.

46. Found that the [implicit destructor translation](#destructor-unwind-coverage)
    accepts two incorrect unwind claims. Checked the MIR for the actual
    targets and added that check to the main driver. Changed the lending
    and destructor helpers to explicit drops. Added a safe slot client
    with an explicit drop between two exchanges. Its unwind proof must
    recover the vector with the first replacement installed. The new
    controls reject suppressing that unwind and restoring stale data.

47. Extended the by-value index to the value behind an
    [existing borrow](#indexing-the-value-behind-a-borrow). Returning
    the original reference needs no allocator bound for the incoming
    lifetime. Using the index for a returned slot also requires the
    receiver to cover that index. The checked caller chooses its
    function lifetime. Added compiler checks of the exact inferred
    outlives bounds and the variance of the two declaration sets.

48. Kept the original declarations and hid the allocator lifetime
    under a closed borrow. Checked [independent shortening](#shortening-both-lifetimes-on-the-covariant-declarations)
    of both lifetimes, transfer under `Send` bounds and safe use for
    their common subregion. Both proofs and refinements passed. The
    compiler comparisons cover nine callers and both target copies.

49. Extended the [borrowed client](#repeated-replacement-through-one-slot)
    with a generic replacement loop and tracked the exact values through
    pop. The pinned translation rejected unreachable cleanup for a
    pending value across ghost statements. Explicitly draining the
    move buffers before implicit drop kept dead-code checks enabled.
    A separate no-std check tests destructor unwind and five incorrect
    executable variants. The unresolved public allocator bound remains
    specific to converting a loan for the full receiver lifetime.

50. Checked a [direct loop](repros/slot_many.rs) on the reference from
    the public push call, including exact recovery if the final explicit
    drop unwinds. Two ghost bindings before push produced a dead cleanup
    diagnostic in unwind mode. Moving them inside the success branch
    kept all checks enabled. The public prototype still uses conditional
    support for expiring storage with bytes. All three receiver checks
    use the same Rust loop. Four incorrect executable variants compiled
    and failed the intended proof obligations.

51. Used the lifetime of a [borrowed allocator field](repros/field.rs)
    to return an ordinary mutable reference for the full borrow of a
    temporary vector. The lifetime of the entire outer borrow failed
    the allocator bound. Choosing the lifetime of `scope` allowed
    `lend` to derive the storage relation from the original vector.
    The two safe clients passed in both modes without an assumption
    flag. Both lender paths now use them for replacement and pop.

52. Traced the modeled unwind before implicit cleanup to the
    `NonNull::cast` contract. A direct transmute failed with a pointer
    type mismatch. The [inlined checks](#inlined-control-flow) now
    cover the actual compiled blocks independently. Proved the bounds
    in the covariant unwind crate and detected the added panic in
    both methods. No new assumption is needed.

53. Connected the allocator witness to the actual receiver and
    result in rustc's region dump. Detected two compiling witnesses
    that leave executable MIR unchanged. The ordinary prototype uses
    the existing allocator assumption exactly once per run.
54. Recovered the exporter's elided lifetime name from an isolated
    failed ownership conversion. Verified the original push signature,
    conditional slot conversion and caller proofs in both panic modes.
55. Proved preservation of the inner pointer and built a decoder
    from one matching zero-sized input. Checked the required conditional
    ownership result, both panic modes of the round trip, two refinements
    and 13 mutations. Rechecked the shared decoder with the allocator clients.
56. Rejected a vacuous transparent-wrapper coercion with a rustc
    layout counterexample. Verified an owned header move instead.
    The nonempty case retains the matching zero-sized input. The
    empty case accepts unrelated types of equal size and alignment.
57. Checked a [by-value reference client](#shortening-stored-mutable-references)
    with a typed read and write per initialized slot. The earlier decoder
    diagnostic reproduces when the write is removed. Both panic modes
    preserve the original sequence of addresses through the round trip.
58. Removed the size and alignment premises from the reference client.
    Checked both layout outcomes and verified the source ownership
    implication. Confirmed the selected branch in optimized generic
    MIR and reversed it with a slice-reference control.
59. Proved push and pop with access to at most one element, then checked
    [the caller retaining the prefix](#keeping-the-prefix-with-the-caller).
    This removes the reference loop for that operation sequence. It also
    removes the full-borrow premise for the old elements.
60. Recovered both methods' full postconditions from the smaller
    contracts in the public prototypes. Moved the storage split out
    of the wrapper body to keep its Rust call free of extra cleanup
    paths. Checked exact recovery using the ordinary borrowed view.
61. Moved the storage check into a one-use borrow. Two ghost cell
    fractions connect the caller's lifetime information to the current
    length. Verified that a pop from full capacity can restore ordinary
    ownership even when the new spare storage needs a shorter loan.
62. Connected `local_entry` to the actual `exchange` call. Two checks
    of the same crate allow a safe caller to return the original
    mutable loan and both owned values. Starting the output at `None`
    resolved the unreachable cleanup diagnostic without disabling it.
63. Converted a closed loan with `full_borrow_implies` and a separate
    loan for the permission to close typed storage. Checked the public
    reference and the exact replacement client with the same lemma.
    The client returns the storage fraction before pop.
64. Hid the storage fraction in a ghost cell shared by the loan and
    its lender. Checked repayment after an ordinary mutable reference
    expires. Reopening the public backing alone loses the record
    identity. Moving the spare split to the client's safety proof
    avoided a dead cleanup block before push.
65. Kept the right to reverse the lifetime trade outside the whole
    push, replacement and pop sequence. The adapter recovers the
    caller's fraction after either cleanup path. Verified a safe
    caller returning the original loan and both values using the
    same interface and an ordinary borrowed vector.
66. Moved the tracked loan into the production push proof and
    required its duration to match the elided signature. The public
    conversion and the exact caller use the same checked delivery.
    Tested early access, reuse of the end permission and substitution
    of a longer call lifetime.
67. Moved both array ranges and the right to end the loan outside
    the functional push contract. Checked the same slot conversion
    for both callers, including cancellation, replacement and recovery.
    Confirmed that opening the request cannot expose either range or
    the end permission.
68. Checked the ordinary loan and both returned values in one pass.
    Named the child at the actual push call, moved the worker's
    storage trade inside the exchange and checked the reborrows in
    rustc's region dumps. The exact client keeps the reference local.
    This version passed 61 controls in 262.6 s with peak child RSS of
    581,548 KiB and statement counts of 1,078 and 1,128.
69. Replaced the worker's direct storage trade with the same activation
    used in the public proof. Proved typed access and release from the
    child token alone with the activated slot. Added competing accesses
    in rustc and VeriFast, including a second attempt with a live token.
70. Paired the marked slot with an opaque resource, then checked the
    shorter reborrow for replacement using the public conversion.
    Verified recovery of the function token before the original loan
    closes. Replayed the existing proof inputs after sharing the runner.

## Files and follow-up

* Added `verifast-proofs/alloc/vec/mod.rs/` with `original/{raw_vec,vec}/mod.rs`,
  `verified/{raw_vec,vec}/mod.rs`, `clients.rs`, `loans.rs`, `loan_clients.rs`,
  `reborrow.rs`, `round_trip.rs`, `returned.rs`, `check.py`, `functional.py`, `guarded.py`, `verify.sh`,
  `direct.py`, `direct.rs`, `split.rs`, `index.rs`, `indexed.py`, `inlined.py`, `inlined.rs`, `regions.py`,
  `toolchain.sh`, `update.sh`, `.gitattributes`, `LICENSE-VeriFast`, `README.md`, `REPORT.md`
  and `repros/` with the small VeriFast probes, a safe Rust client and the separate
  `variance_loans.rs`, `loan_traits.rs` and `variance_loans.sh` compiler controls, plus
  `obligations.sh` for the region, [scoped caller](repros/scoped.rs) and full-module diagnostics.
  `repros/construct.sh` checks `repros/construct.rs`, `repros/cleanup.rs`
  and `repros/implicit_drop.rs` for construction, unwind recovery and
  the direct implicit cleanup failure. The same script runs the two-crate
  proof using `repros/modular.py`, `repros/assemble.rs`, `repros/through.rs`
  and `repros/consumer.rs`.
  The tracked loan proof uses `repros/tracked.sh`, `repros/tracked.py`
  and `repros/tracked.rs` with the existing caller, `repros/slot_drop.rs`,
  `repros/slot_many.rs` and the storage rules. The implicit destructor diagnostic uses
  `repros/drop_edges.sh` and `repros/drop_edges.rs`.
  The direct calls use `repros/direct_drop.sh`, `repros/direct_drop.py`
  and `repros/direct_drop.rs` with the same recovery lemmas.
  The single-crate destructor check uses `repros/pending.sh`,
  `repros/pending.py` and `repros/pending.rs`. It reuses the assembly
  and recovery proofs above.
  The returning caller uses `repros/returning.sh`, `repros/returning.py`,
  `repros/returning.rs` and `repros/route.rsspec`. It also reuses the
  fixed and indexed refinement checks in `repros/pending.py`.
  The scoped storage check uses `storage.sh`, `storage.py`, `storage.rs`,
  `storage_adapter.rs` and `storage_client.rs` under `repros/`.
  The borrowed index uses `repros/receiver.sh`, `repros/receiver.py`
  and `repros/receiver.rs`. It reuses the caller proofs in `repros/local.rs`
  and the closed and indexed generators.
  The version with two covariant lifetimes adds `repros/covary.sh`,
  `repros/covary.py` and `repros/covary.rs`.
  The same driver now uses `repros/repeat.rs` and `repros/repeat.py` for
  repeated slot changes and the exact caller built from `round_trip.rs`.
  The closed borrow check uses `repros/closed.sh`, `repros/closed.py`,
  `repros/closed_client.rs` and `repros/closed_lemmas.rs`.
  The forwarding check uses `repros/forward.sh`, `repros/forward.py` and
  `repros/forward.rs` and reuses the caller from `repros/storage_client.rs`.
  The single-crate forwarding check adds `repros/local.sh`, `repros/local.py`
  and `repros/local.rs`.
  The two consecutive loans use `repros/lend.sh`, `repros/lend.py`,
  `repros/lend.rs` and `repros/lend.rsspec`. They reuse the forwarder
  and the annotation erasure check in `repros/returning.py`.
  The conditional storage check uses `repros/backing.sh`, `repros/backing.py`,
  `repros/backing.rs` and `repros/supported.rs`.
  The returned slot check uses `deferred.sh`, `deferred_refine.sh`,
  `deferred.py`, `deferred_exact.py`, `deferred.rs` and `deferred_traits.rs`
  in the same directory.
  The independent covariance checks use `transport.sh`, `transport_raw.rs`,
  `transport.rs`, `shorten.rs`, `shorten_round_trip.rs`, `lend_raw.rs`,
  `lend_vec.rs`, `lend_call.rs`, `lend_view.rs` and `decoder.rs` under `repros/`.
  The same command checks `field.rs`, `field.py`, `allocator_unwind.py`, `unwind_raw.rs`,
  `unwind_vec.rs`, `unwind_call.rs` and `unwind_client.rs` there.
  The zero-sized case adds `zero_transport.sh`, `zero_transport.py`,
  `zero_inner.rs`, `zero_prefix.rs` and `zero_client.rs` under `repros/`.
  The owned client adds `zero_move.rs`, `zero_take_header.rs` and
  `zero_take_inner.rs` there. The separate size diagnostic uses
  `repros/struct_size.rs` and `repros/struct_size.sh`.
  The reference conversion adds `refs.sh`, `refs.py`, `refs_raw.rs`,
  `refs_slots.rs`, `refs_vec.rs`, `refs_layout.rs` and `refs_client.rs` under `repros/`.
  The one-slot proof adds `frame.sh`, `frame.py`, `frame_vec.rs` and
  `frame_client.rs` in the same directory.
  The public proof adds `partition.sh`, `partition.py`, `partition.rs`
  and `partition_client.rs` there. It shares the one-slot contracts
  with `frame.py`.
  The single-operation view adds `entry.sh`, `entry.py` and `entry.rs`
  in `repros/` and reuses the verifier, mutation and compiler checks in
  `partition.py`.
  The caller returning the original loan adds `scoped_entry.rs`,
  `scoped_entry.rsspec`, `scoped_entry.py` and `scoped_entry.sh` there.
  The shared `elided.py` and `partition.py` commands also accept the
  checked interface for these two passes.
  The closed slot proof adds `closed_slot.sh`, `closed_slot.py`,
  `closed_slot.rs` and `closed_slot_client.rs` in `repros/`. It reuses
  the public proofs and compiler checks in `partition.py`.
  The repayment proof adds `deposit.sh`, `deposit.py`, `deposit.rs`,
  `deposit_return.rs` and `deposit_client.rs` in `repros/`. It reuses
  the closed slot driver and the one-slot proof checks.
  The external reservation adds `prepaid.sh`, `prepaid.py` and
  `prepaid.rs` in `repros/`. It uses the checked interface and outer
  callers from `scoped_entry` and the storage proof from `deposit`.
  The direct loan proof adds `handoff.sh`, `handoff.py` and `handoff.rs`
  in `repros/`. It shares selection, trace and MIR checks with
  `partition.py` and `prepaid.py`. The earlier recorded proof traces
  passed the extracted checks.
  The shared push contract adds `segment.sh`, `segment.py`, `segment.rs`
  and `segment_client.rs` in `repros/`. Both drivers use the staging,
  two verification passes and suite orchestration in `handoff.py`.
  The refactor reproduced the earlier generated inputs and accepted
  the recorded traces for both proofs.
  The nested check adds `repros/paired_slot.sh`, `paired_slot.py`
  and `paired_slot.rs`. It shares the conversion from `closed_slot.rs`,
  the result handoff from `segment.py`, the compiler checks in
  `caller_regions.py` and the driver in `scoped_slot.py`.
  The one-pass check adds `scoped_slot.sh`, `scoped_slot.py`,
  `scoped_slot.rs` and `caller_regions.py` in `repros/`. The shared
  `partition.py` comparison accepts a drop check for this caller.
  Earlier callers keep their original two-drop check.
  `repros/cast.sh` runs the independent pointer cast checks.
  `repros/elided.sh` and `repros/elided.py` check the elided push signature.
  `repros/maybe_size.rs` isolates the existing RawVec warning and
  `repros/zst.sh` checks four zero-sized boundary cases.
* Edited `verifast-proofs/README.md`, `check-verifast-proofs.sh` and
  `patch-verifast-proofs.sh` in that directory. The workflow YAML and production
  sources are unchanged. No tools, generated crates or logs are included.
* **Phase 2** should first resolve how the compiler supplies the outlives
  fact for nonzero-sized slots without static backing. The indexed
  witness covers owned values and the value behind a borrowed header.
  The caller still needs to justify the requested access lifetime.
  The direct arrays cover scoped use of an existing borrow. The closed receiver conversion works at any lifetime.
  The client derives access to a slot with expiring storage for a local
  reborrow. The scoped forwarder can return that reference across a call
  while the outer caller controls the end of the loan. A single crate now
  checks this use on ordinary storage, including recovery on unwind.
  A second check repeats the loan from an ordinary view in the same
  crate and repays the temporary allocator fraction each time. The public
  prototype with ordinary ownership still needs a
  derivation of the ordinary reference permission for the whole receiver
  lifetime when the element is nonzero-sized and storage can expire.
  The conditional storage proof isolates the additional resource to
  allocations containing bytes without a static guarantee.
  The tracked loan proof checks the public conversion and local exact
  exchanges through one contract. It still needs that support to let a
  nonzero-sized slot escape on storage that may expire.
  The modular caller handles implicit drop through a checked conversion.
  The single-crate destructor proof works when the caller consumes the
  answer. The returning client verifies the same crate in two passes and
  gives both values back. The direct constructor statements now pass
  across two crates with a transparent result. The single-crate version
  with the original pair still needs to recover the vector before
  implicit drop. The remaining variance steps are layout
  preservation, field identity and decoding of initialized bytes. Then tackle
  `set_len`, `from_raw_parts`, `from_parts`, `from_parts_in` and
  `into_raw_parts_with_allocator` to test construction and round-trip ownership.
  The latter three correspond to older challenge names. Follow with
  `spare_capacity_mut` and `split_at_spare_mut` to generalize the loan
  continuation once the `MaybeUninit` size conflict has been resolved.
  Model partially dropped ranges and unwinding guards before `truncate`
  and `clear`. Require explicit evidence for any destructor unwind edge
  that resumes in a cleanup block.
