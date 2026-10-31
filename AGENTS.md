# ac-otp: the example that drives the stack

For agents picking up work on the AC stack. The working rules for every package are in
`../ac-core/AGENTS.md` (§ Working on the stack); read them first. Keep this file current: record
every finding.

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

## State: done

Maurer's one-time pad, at error `0`, over any finite additive group, standard axioms throughout:

| file | what | cost (`#count_heartbeats`) |
|---|---|---|
| `Defs` | resources, `enc`/`dec` as a local protocol, the simulator | — |
| `Run` | `KlPMF`'s normal form (`det_norm`, `ac_norm`) | — |
| `Available` | `otp_available`, directly | 24.8k |
| `Secure` | `otp_secure`, `otp_cell`, `otp_constructs`; `otp_secure_eager` (by `HomOn`) | the pad's proof ~42k with `Compose`'s availability; the file 61.9k |
| `Compose` | `two_pads` (`par`), `trunc_then_otp` (`frame`, `seq`) | each composition theorem < 0.5k |
| `Lang` | the same claim in ac-lang, `otp_secure_holds` by `by_coupling`; `pipe_secure` (truncation then the pad) by `pipe_secure.proof … (otp_secure_holds G)`, verbatim | 42.0k (was 45.4k); truncation 11.5k |

Clean `./build.sh` ~22 s with the stack built. `Lang.lean` is the only file importing `ACLang`; its
specification is 90 lines against `Defs.lean`'s 230, its proof ~30.

**Next, not started:** a *computational* pad (a PRG stream cipher): the first computational bound as
an ac-core ε-2-cell against a class of efficient distinguishers.

## Findings

Record each as: what happened, where, which package it concerns, where it was routed. Landed
findings are in git and the packages' `AGENTS.md`; what is left:

- **C5 (ac-core). Blockers must match syntactically at a `seq` joint.** `frame` gives `βKEY ‖ βAUT`,
  so the pad is restated with that blocker (`Compose.lean`); ac-core's `of_equiv` covers `π`, `σ`
  only. ac-lang's `ConstructsAgainst.retarget`/`congr_block` do this: candidate for promotion.
- **C7 (ac-core). Small frictions.** `AC.dist` is ambiguous with Mathlib's `dist` under `open AC`;
  `h : α ≈ β` has no dot notation for `symm`/`trans`; a resource with no adversarial ports still
  carries an `∅` every step proof must `elim`.
- **K (ac-classical).** The bare model `ACClassical.KlPMF` imports `ACLang.Target.Classical`, so it
  depends on the language.
- **L4 remnant (ac-classical).** `PMF.pure_map`, `kernel_ofKernel`, `cast_eq` did not fire under
  `simp` on values typed by register carriers (`(reg KlPMF Bool).carrier`); cause not pinned down.
  Not met in the fused proofs.

**Lessons kept** (for proofs by hand on the core): Kleisli state maps are stochastic simulations, so
a coupling needs nothing new from `≈` (C1); an unreachable state needs a simulation up to a
normaliser (`Resource.HomOn`, C2); availability from security (`Secure.available_of_equiv`) is ten
times cheaper than a direct blocked-worlds simulation (C6); leaf definitions must be `@[reducible]`
or `simp`'s `det` lemmas fail silently on their states (K2).

## Checking work

`./build.sh` (fails on a failed build or on `maxHeartbeats 0`); after a change upstream,
`../ac-core/scripts/stack.sh`.
Build only through `build.sh` (diagnostics only, at most 80 lines): never raw `lake build`, whose full log floods the context. A one-file check (`lake env lean F.lean`) goes through `2>&1 | head -40`.
