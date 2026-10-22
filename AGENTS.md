# ac-otp: the example that drives the stack

For agents picking up work on the AC stack. The working rules for every package are in
`../ac-core/AGENTS.md` (§ Working on the stack); read them first. Keep this file current: mark
subtasks as they land, and record every finding.

## Why this repo exists

The stack (ac-core ← ac-lang ← ac-helpers ← ac-classical) was built bottom-up, and no real protocol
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

- [ ] **1. Resources and converters** (`ACOtp/Defs.lean`). `KEY n` (a uniform key, drawn at
  `init` with `ACClassical.KlPMF.unifK`, read once by each party), `AUT M` (Alice sends; Eve taps and
  sees the message; Eve says when to deliver; Bob receives), `SEC n` (as `AUT`, but Eve sees only that
  something was sent). Converters `enc`, `dec`, and the protocol as a local protocol
  (`AC.Parties.tensor`). The simulator `σ`, as in dsl.md §9.1: on a tap, draw `c` uniformly, once.
  Done when: it all elaborates, with interfaces as `AC.Interface KlPMF`.
- [ ] **2. Availability** (`ACOtp/Available.lean`): with Eve's ports blocked, real ≈ ideal. Expect a
  simulation (`AC.Converter.Hom`) or a direct `resource_equiv_iff` argument.
- [ ] **3. Security** (`ACOtp/Secure.lean`): `Secure Set.univ … σ (fun _ => 0)`, then the
  2-cell form via `AC.perfectlySecure_iff_cell`. **The crux**: the two sides have different states
  (key and ciphertext versus message and `c`), and what relates them is a coupling (`c = m ⊕ k`), not
  a state correspondence. Try a *stochastic* simulation first: a kernel from the ideal state to the
  real one (nothing sent: a uniform key; sent, not tapped: a uniform key; tapped: `k = m ⊕ c`). Kleisli
  state maps may be enough. If they are not, that is the headline finding: say what `≈` lacks.
  Done when: `otp_constructs : Constructs … 0 0` builds, `#print axioms` shows the standard three.
- [ ] **4. Composition**: two pads side by side (`ConstructsAgainst.par`) and a pad after a key
  resource built by another step (`seq`), to exercise the composed errors. Done when both build.
- [ ] **5. The same claim in ac-lang** (`ACOtp/Lang.lean`, the only file allowed to import
  `ACLang`): the spec in the language, its generated claim, and a proof that it is the statement of
  phase 3 (`rfl` or `of_equiv`). Compare the proof effort with phases 2–3: lines, heartbeats,
  unfoldings needed through sealed definitions.
- [ ] **6. Report**: a findings summary below, each routed to its package's `AGENTS.md`.

**Later, not in this repo's first round:** a *computational* pad (a PRG stream cipher), once
`../ac-lang/plans/security-is-core.md` and `../ac-lang/plans/vcvio-cost.md` have landed. It will be
the first test that a computational bound is an ac-core ε-2-cell against a class of efficient
distinguishers. Schnorr (`../AC_Schnorr`) is the next example after that, in its own repo.

## Findings

Record each as: what happened, where (file:line), which package it concerns, and where it was
routed.

- *(scaffold)* `ACClassical.KlPMF` imports `ACLang.Target.Classical`, so the bare classical model
  depends on the language and this repo builds ac-lang without using it. Routed to
  `../ac-classical/AGENTS.md`.

## Checking work

`./build.sh` (fails on a failed build or on `maxHeartbeats 0`); after a change upstream,
`../ac-core/scripts/stack.sh`.
