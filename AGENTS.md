# ac-otp: the example that drives the stack

For agents picking up work on the AC stack. The working rules for every package are in
`../ac-core/AGENTS.md` (§ Working on the stack); read them first. Keep this file current: mark
subtasks as they land, and record every finding.

## Why this repo exists

The stack (ac-core ← ac-lang ← ac-helpers, ac-lang ← ac-classical) was built bottom-up, and no real protocol
has been proved on it. This repo proves one, Maurer's **one-time pad**, to find out what is missing
or slow before more features are added. The point is the **findings**, as much as the proof.

## Constraints

- **ac-core terms only** in phases 1–4: resources, converters, `Constructs`, `≈`, `sysq`, written by
  hand. The one other import is the classical model `ACClassical.KlPMF`. Nothing from `ACLang.*`, so
  the proof is a reference that does not depend on the language.
- **No edits to other packages from here.** What this example needs from them is a finding (below),
  routed as the working rules say.
- **No `maxHeartbeats 0`** (`build.sh` rejects it). Record any heartbeat raise as a finding, with the
  count from `#count_heartbeats in`.
- Terse, literate Lean; module headers carry the prose.

## Plan

The statement: `[KEY n, AUT (Bits n)] --otp--> SEC n` at error `0`, for availability and security;
`Bits n := Fin n → Bool`, or `ZMod 2`-vectors if xor lemmas come easier. The old spec is
`../AC_DSL/docs/dsl.md` §9.1–9.3 (resources and simulator in the old syntax). Its systems are
**call-return and one-shot**: Alice sends once, Bob asks to receive, Eve taps.

- [x] **1. Resources and converters** (`ACOtp/Defs.lean`). `KEY n` (a uniform key, drawn at
  `init` with `ACClassical.KlPMF.unifK`, read once by each party), `AUT M` (Alice sends; Eve taps and
  sees the message; Eve says when to deliver; Bob receives), `SEC n` (as `AUT`, but Eve sees only that
  something was sent). Converters `enc`, `dec`, and the protocol as a local protocol
  (`AC.Parties.tensor`). The simulator `σ`, as in dsl.md §9.1: on a tap, draw `c` uniformly, once.
  Done when: it all elaborates, with interfaces as `AC.Interface KlPMF`. *Done (Claude, 2026-10-22,
  uncommitted).*
- [x] **2. Availability** (`ACOtp/Available.lean`): with Eve's ports blocked, real ≈ ideal. Expect a
  simulation (`AC.Converter.Hom`) or a direct `resource_equiv_iff` argument. *Done: `otp_available`,
  and `otp_available_of_secure` in `Compose.lean` (finding C6).*
- [x] **3. Security** (`ACOtp/Secure.lean`): `Secure Set.univ … σ (fun _ => 0)`, then the
  2-cell form via `AC.perfectlySecure_iff_cell`. **The crux**: the two sides have different states
  (key and ciphertext versus message and `c`), and what relates them is a coupling (`c = m ⊕ k`), not
  a state correspondence. Try a *stochastic* simulation first: a kernel from the ideal state to the
  real one (nothing sent: a uniform key; sent, not tapped: a uniform key; tapped: `k = m ⊕ c`). Kleisli
  state maps may be enough. If they are not, that is the headline finding: say what `≈` lacks.
  Done when: `otp_constructs : Constructs … 0 0` builds, `#print axioms` shows the standard three.
  *Done: `otp_secure`, `otp_cell`, `otp_constructs`; Kleisli state maps are enough (C1); unreachable
  states need an invariant the core lacks (C2).*
- [x] **4. Composition** (`ACOtp/Compose.lean`): two pads side by side (`ConstructsAgainst.par`)
  and a pad after a key resource built by another step (`seq`), to exercise the composed errors.
  Done when both build.
  *Done: `two_pads`, `trunc_then_otp` (key truncation, `frame`d beside `AUT`, then the pad; C5).*
- [x] **5. The same claim in ac-lang** (`ACOtp/Lang.lean`, the only file allowed to import
  `ACLang`): the spec in the language, its generated claim, and a proof that it is the statement of
  phase 3 (`rfl` or `of_equiv`). Compare the proof effort with phases 2–3: lines, heartbeats,
  unfoldings needed through sealed definitions. *Spec and statement done (Claude, 2026-10-22); with a
  prototype of the missing reading (K3), the first simulation goes through on the generated systems,
  at 15 times the cost (L3, L4).* **Done** (Claude, 2026-10-23): `otp_secure_holds :
  otp_secure.statement G`, standard axioms, not through phase 3 but directly: each generated
  component `≈` a flat one on its faces, then the hand proof's two simulations on the flat worlds,
  and availability from security. ~145k heartbeats against ~30k by hand (breakdown and findings in
  `../ac-lang/AGENTS.md`, task 1). `resR`, `sumRelabel_f`, `eqToHom_det`, the `IsEmpty` instance,
  the hand-written `quiet` and every `erw` are gone; `unseal_spec` is one line per declaration.
  **Since 2026-10-24** (`../ac-lang/plans/fast-proofs.md`): the flat copies are gone. The proof is
  `by_coupling κG up to νG [SEC, otp_secure, KEY, AUT, otp, deliverA, deliverS] with c s r` and the
  pad's three equations: 45.4k heartbeats (hand ~42k), no unsealing, ~30 lines. **Composability**:
  `pipe_secure` (key truncation, then the pad) is proved by `pipe_secure.proof G (trunc_holds G)
  (otp_secure_holds G)`, the pad's proof as it is; `trunc_holds` is `by_coupling` and one `simp`.
- [x] **6. Report**: a findings summary below, each routed to its package's `AGENTS.md`.

**Later, not in this repo's first round:** a *computational* pad (a PRG stream cipher), once
`../ac-lang/plans/security-is-core.md` and `../ac-lang/plans/vcvio-cost.md` have landed. It will be
the first test that a computational bound is an ac-core ε-2-cell against a class of efficient
distinguishers. Schnorr (`../AC_Schnorr`) is the next example after that, in its own repo.

## Findings

Record each as: what happened, where (file:line), which package it concerns, and where it was
routed. Numbers: `#count_heartbeats in` (units of `maxHeartbeats`, default limit 200000); clean
`./build.sh` of this repo 22 s, Mathlib and the stack built; each file elaborates 0.3–3.3 s over the
3.2 s import baseline.

**Results.** `otp_constructs : Constructs [KEY, AUT] otp SEC blockR blockF sim 0 0` over any finite
additive group (`Bits n` is `otp_constructs_bits`), its 2-cell `otp_cell`, `two_pads` (`par`) and
`trunc_then_otp` (`frame`, then `seq`), and `otp_secure_eager` (an eager simulator, by `HomOn`):
standard axioms only. Files, after ac-core's tasks 1–3: `Defs` (225 lines), `Run` (the classical
normal form, 125), `Available` (55), `Secure` (210, the eager simulator included), `Compose` (155),
`Lang` (370).

*ac-core*

- **C1. The crux is not a gap: Kleisli simulations are enough.** In `KlPMF` a state map is a Markov
  kernel, so ac-core's `Resource.Hom` already is a stochastic simulation; the coupling `k = c - m` is
  one (`Secure.lean:138`, 4.5k heartbeats, the cryptography being one `bind_uniform_equiv`). `≈`
  needs nothing new for the pad. Routed: ac-core (for the record).
- **C2. A simulation commutes at every state, reachable or not.** The ideal world has an unreachable
  state (`sim` holds a `c`, `SEC` no message) that no simulation can map; a flat ideal world whose
  state type rules it out (`Secure.lean:83`) and a deterministic simulation to the real ideal world
  (`Secure.lean:105`, 7.3k) work around it. A simulator that draws `c` at `init` is
  cryptographically fine but has no `Resource.Hom` at all. AC_DSL had the fix, not ported to
  ac-core: `Resource.HomOn`, a simulation up to an invariant given as an idempotent normaliser
  `I : State ⟶ State` (`../AC_DSL/core/AcCore/Laws.lean`; used by AC_BB84). With it, the normaliser
  "nothing sent, forget `c`" removes `idealF`, and "nothing sent, redraw `c`" (a kernel) should
  cover the eager simulator (on paper only). *(An earlier version of this finding said the core
  cannot express invariants; it can, as normalisers.)* Routed: ac-core, task 3. **Landed**
  (2026-10-22): `ideal_realF` is one `HomOn` (normaliser "nothing sent, no `c`"), replacing
  `idealF`, `tapF` and two simulations; the eager simulator `simE` is proved with "nothing sent,
  redraw `c`" (`otp_secure_eager`), standard axioms. Heartbeats: 22.7k against 7.6k + 4.5k (`step_I`
  8.6k, `step` 13.5k; computing the ideal world's step is 5.0k and 6.0k of these, paid in each
  field; the rest is goals on the composite's state), eager 22.6k; splitting cases lazily and closing
  deterministic goals by `rfl` took the first from 62k. Moved to ac-helpers
  (`ACHelpers/Core/HomOn.lean`) on 2026-10-23, same names; heartbeats unchanged.
- **C3. No way to compute a concrete composite's step.** The composites (`comp`, `parL`, `parR`,
  `relay`, `toRes`, `attach`, `restrictL/R`) are `@[reducible]` and the `run` lemmas are stated on
  projections; `simp` reduces `(α.comp β).answer k` to its field before `run_subst` can match, and
  stalls on `eval (subst …)`. Unfolding everything instead fails at max recursion depth after 228k
  heartbeats. `toRes_comp` cannot fire under `simp` for the same reason (rewritten with `rw` into
  `attach` form, `Secure.lean:54`). The workaround is `Run.lean`: projections as `rfl` equations,
  `Relabel.mid` port equations, `simp (config := {proj := false})` (`ac_unfold`), a 3-line
  `equiv_of_hom` (`Run.lean:38`). The model-generic part (~40 lines) belongs in ac-core.
  Routed: ac-core, task 2. **Landed** (2026-10-22): `AC/Unfold.lean`, moved to ac-helpers
  (`ACHelpers/Core/Unfold.lean`) on 2026-10-23, the projection equations staying in ac-core; `Run.lean` keeps only the
  `KlPMF` normal form (200 → 125 lines), and the worlds' steps compute from `(W.comp α).toRes` with
  no hand-written `rw` (`real_toRes`, `ideal_toRes`, `realBlocked_toRes` gone). Heartbeats +3–5%
  from the larger lemma set (`realBlocked_idealBlocked` 25.3k → 26.2k).
- **C4. `Converter.pair` and `Parties.tensor` are opaque.** Both are plain `def`s, so
  `(X.pair Y).State` and a local protocol's state do not reduce at `simp`'s transparency; a map typed
  through them silently fails to unify with the unfolded state. `simp only [Parties.tensor]` on
  `.both .one .one` gives type-incorrect terms (`Parties.one.Party ⊕ …` vs the abbreviation), so
  `otp` is defined as `relay ; (enc ‖ dec)` and proved equal to the `Parties.tensor` form by `rfl`
  (`Defs.lean:125,132`). Routed: ac-core, task 1. **Landed** (2026-10-22): `otp` is defined with
  `Parties.tensor` and the proofs built unchanged.
- **C5. Blockers must match syntactically at a `seq` joint.** `frame` produces `βKEY ‖ βAUT`; the pad's
  own `blockR` is a different converter, so the pad is restated with the pair-shaped blocker
  (`Compose.lean:37,63`). ac-core cannot change a construction's blockers up to `≈` or along a map of
  `Z` (`of_equiv` covers `π`, `σ` only); ac-lang has `ConstructsAgainst.retarget` and
  `congr_block` for exactly this. Routed: ac-core (candidate promotion of `retarget`).
- **C6. Availability from security is ten times cheaper.** `Secure.available_of_equiv` needs `sim ; βR
  ≈ βF`, one converter simulation against every resource: 2.7k (`Compose.lean:69`) or 4.2k
  (`Compose.lean:50`) heartbeats, against 24.8k for the direct blocked-worlds simulation
  (`Available.lean:45`). The composition theorems themselves (`seq`, `par`, `frame`, `mono`, their
  `by simp` class closures included) each cost under 500. Routed: ac-core (for the record).
- **C7. Small frictions.** `AC.dist` is ambiguous with Mathlib's `dist` under `open AC`;
  `Converter.Equiv.symm`/`trans` have no dot notation on `h : α ≈ β` (its type is
  `HasEquiv.Equiv`), so chains are written out; a resource with no adversarial ports still carries an
  `∅` that every step proof must `elim`. Routed: ac-core.

*ac-classical*

- **K1. No morphism-level normal form for `KlPMF`.** Only kernel-level `simp` lemmas exist. The
  missing ones (structure maps and whiskerings as `det`, `det`/`ofKernel` composition, `unifK` as an
  `ofKernel`, `det_ext`, `ofKernel_ext`; `Run.lean` §det, ~80 lines) let a deterministic simulation
  step collapse to `det f = det g` and close by `rfl` (`det_norm`). Routed: ac-classical.
- **K2. Leaf definitions must be `@[reducible]`.** `kernel_det`, `PMF.pure_bind` and the `det` lemmas
  fail silently when a type mentions the state of a semireducible definition (`(enc G).State`),
  because unification at `simp`'s transparency cannot unfold it. Every leaf in `Defs.lean` is
  `@[reducible]` for this. Routed: ac-classical.
- **K3. No reading of a classical converter in the classical model.** `kernel_res_step` covers a
  generated *resource*; nothing read `run R (h.answer j)` for a generated *converter* against an
  arbitrary resource, which is what any generated world is made of. Prototyped in `Lang.lean`
  (§ Toward a proof): `runE` (code run against a resource) and `kernel_run_answer`, by induction on
  `Eff` like `kernel_toProg`, ~70 lines; ~160 with the morphism-level forms `Run.lean` needs
  (`run_answer`, `close_answer`, `close_init`); 11k heartbeats in all, written in an afternoon.
  Routed: ac-classical, to move there.
- *(scaffold)* `ACClassical.KlPMF` imports `ACLang.Target.Classical`, so the bare classical model
  depends on the language and this repo builds ac-lang without using it. Routed: ac-classical.

*ac-lang*

- **L1. The specification is easy to write.** `Lang.lean` is 90 lines of specification against 230
  by hand, and elaborated as written apart from L2: lazy sampling, `+` from a section instance,
  `Option` methods in expressions. Routed: ac-lang (for the record).
- **L2. `blocking` for a resource with no adversarial ports.** It is still required (`:= skip`), and
  unlike the other commands it does not read off its resource's instances: `KEY K` draws, and the
  declaration fails on `Fintype K` until `[Fintype K] [Nonempty K]` are written by hand
  (`Lang.lean:94`). Routed: ac-lang.
- **L3. The generated claim is not phase 3's.** Its shape is the same (`Lang.lean`, checked by
  `rfl`), but its systems are generated: `CIface` faces with inductive ports, each resource
  `N.res.toConv.comp (relay …)`, parties compiled `Eff` code. So it is neither `rfl` nor `of_equiv`
  to phase 3, and relating them, or proving it directly, needs the generated worlds' steps. With
  K3's prototype that works: the flat ideal world simulates the generated ideal world
  (`idealFG_idealG`, all ports). The rest of the proof (the real side, the coupling, availability) is
  the same bookkeeping and was not done. No claim of the language is proved in the stack yet.
  Routed: ac-lang, ac-classical.
- **L4. Proofs on generated terms cost 15 times more, for avoidable reasons.** `idealFG_idealG`
  takes 114k heartbeats and ~10 s; its hand-written twin `idealF_ideal` 7.3k and ~1 s. What made it
  hard, each worked around in `Lang.lean`:
  - `CIface.Handler.res` is a plain `def` (unlike `Handler.conv`), so a generated resource's `State`
    is opaque at `simp`'s transparency, as ac-core's `pair` is (C4); Lean refuses
    `attribute [local reducible]` on it, so the proof goes through a reducible copy `resR`.
  - Generated relays use `CIface.sumRelabel` (`f := id`). Rewriting their ports with a `simp` lemma
    rewrites the types but not the relays' proofs, leaving ill-typed terms that `rw` then refuses;
    `dsimp` keeps them consistent. Their `eqToHom`s are between objects equal but not syntactically
    (`eqToHom_det`, to a `cast`).
  - `PMF.pure_map`, `PMF.pure_bind`, `kernel_ofKernel`, `cast_eq` and `close_init` do not fire under
    `simp` on values typed by register carriers (`(reg KlPMF Bool).carrier`), and need `erw`/`rw`;
    the cause is not pinned down (a non-reducible step in the register instance chain, or the
    discrimination tree's handling of implicit types).
  - Instance search for `IsEmpty CIface.empty.iface.Port`, even for `IsEmpty PEmpty`, times out with
    `ACLang` imported; the instance is given by hand.
  - Seven generated names must be unsealed for one simulation; finding which takes trial and error.
  Routed: ac-lang (reducibility of `Handler.res`, relay shape), ac-classical (register carriers).

## Checking work

`./build.sh` (fails on a failed build or on `maxHeartbeats 0`); after a change upstream,
`../ac-core/scripts/stack.sh`.
