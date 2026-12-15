/-
# The one-time pad in ac-lang, model-generic

Maurer's one-time pad, written **once** over any model `C` (`[AC.Model C] [ACLang.Classical C]`)
using the shared resources of `ac-std` (`KEY`, `KEY_ABORT`, `AUTH1`, `SEC1`, `SEC_ABORT`), and
proved **once** for every model whose classical part reads as kernels (`[ACClassical.ClassicalKernels C]`,
which includes both `ACClassical.KlPMF` and `ACQuantum.QSys`):

1. **`otp` / `otp_secure`**: from a pre-shared uniform key `KEY G` and a one-shot authenticated
   channel `AUTH1 G`, constructs a one-shot secure channel `SEC1 G` at error `0` (`otp_secure_holds`).
2. **`trunc` + `pipe`**: key truncation composed with `otp` (`pipe_secure_holds`), reusing
   `otp_secure_holds` verbatim.
3. **`otp_abort` / `otp_abort_secure`**: from a QKD-style abortable key `KEY_ABORT G` and `AUTH1 G`,
   constructs `SEC_ABORT G` at error `0` (`otp_abort_secure_holds`), so QKD protocols (`ac-bb84`,
   `ac-ekert91`, …) compose directly with the one-time pad via `;`.
-/
import ACStd
import ACClassical.Coupling

open AcSpec ACLang ACStd ACClassical.KlPMF CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace ACOtp.Lang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [AC.Model C]
  [ACLang.Classical C]

model C

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G] [CanHold C G]

/-! ## One-time pad over a pre-shared key (`KEY G`) -/

protocol otp where
  assumes key  : KEY G
  assumes chan : AUTH1 G
  builds  sec  : SEC1 G

  converter enc at A :=
    on out.Send m =>
      k <- key.Read
      chan.Send (m + k)
      reply out.Sent

  converter dec at B :=
    on out.Receive =>
      x <- chan.Receive
      k <- key.Read
      reply out.Got (x.map (· - k))

claim otp_secure : [ key : KEY G, chan : AUTH1 G ] -[ otp, 0 ]-> sec : SEC1 G
where
  simulator sim :=
    state c : Option G := none
    on out.chan.Read =>
      sent <- sec.Read
      when not sent: reply out.chan.Message none
      when c is none: c <-$ uniform G
      reply out.chan.Message (some (c value))
    on out.chan.Deliver =>
      sec.Deliver
      reply out.chan.Done

/-- The generated claim is a construction of the core. -/
example : ∃ m, otp_secure.statement (C := C) G = AC.Constructs ((KEY (C := C) G).pair (AUTH1 (C := C) G))
    (otp (C := C) G) (SEC1 (C := C) G)
    (((KEY.skip (C := C) G).par (deliver1 (C := C) G)).comp (otp_secure.zeta (C := C) G))
    (deliverSec1 (C := C) G)
    ((otp_secure.sim (C := C) G).comp (AC.Converter.relay m)) (fun _ => 0) (fun _ => 0) := ⟨_, rfl⟩

section proof

variable [ACClassical.ClassicalKernels C]

/-- The normaliser: the simulator's draw is forgotten while nothing was sent. -/
def νG : Option G × Option G × Bool × PUnit → PMF (Option G × Option G × Bool × PUnit)
  | (c, s, r, u) => PMF.pure (if s.isSome then c else none, s, r, u)

/-- The coupling: from the simulator's draw and `SEC1`'s message, `AUTH1`'s ciphertext and `KEY`'s key. -/
def κG : Option G × Option G × Bool × PUnit → PMF (Option G × Bool × G × PUnit)
  | (_, none, r, _) => (PMF.uniformOfFintype G).map fun k => (none, r, k, ⟨⟩)
  | (none, some m, r, _) => (PMF.uniformOfFintype G).map fun k => (some (m + k), r, k, ⟨⟩)
  | (some c, some m, r, _) => PMF.pure (some c, r, c - m, ⟨⟩)

/-- **The pad's claim, proved once for every classical-kernel model (`KlPMF`, `QSys`, …)**: error `0`. -/
theorem otp_secure_holds : otp_secure.statement (C := C) G := by
  by_coupling (κG G) up to (νG G) [SEC1, otp_secure, KEY, AUTH1, otp, deliver1, deliverSec1] with c s r
  all_goals first
    | simp [sub_sub_cancel]
    | (rw [← bind_uniform_equiv (Equiv.addLeft s)]; simp)

end proof

/-! ## The pad, composed with key truncation -/

protocol trunc where
  assumes key  : KEY (G × G)
  builds  half : KEY G

  converter keepA at A :=
    on out.Read =>
      k <- key.Read
      reply out.Value k.1

  converter keepB at B :=
    on out.Read =>
      k <- key.Read
      reply out.Value k.1

claim trunc_secure : [ key : KEY (G × G) ] -[ trunc, 0 ]-> key : KEY G
where
  simulator sim := skip

protocol pipe := trunc_secure on key ; otp_secure

claim pipe_secure : [ key : KEY (G × G), chan : AUTH1 G ] -[ pipe ]-> sec : SEC1 G

/-- The coupling: the kept half, and a uniform other half. -/
def κT : G × PUnit → PMF ((G × G) × PUnit)
  | (k, _) => (PMF.uniformOfFintype G).map fun k' => ((k, k'), ⟨⟩)

omit [AddCommGroup G] in
/-- **Keeping half a uniform key** is a uniform key. -/
theorem trunc_holds [ACClassical.ClassicalKernels C] : trunc_secure.statement (C := C) G := by
  by_coupling (κT G) [KEY, trunc, trunc_secure] with k
  simp [κT, PMF.map, bind_uniform_prod, Function.comp_def]

/-- **The pipeline, proved from its steps**: the pad's proof, reused verbatim. -/
theorem pipe_secure_holds [ACClassical.ClassicalKernels C] : pipe_secure.statement (C := C) G :=
  pipe_secure.proof (C := C) G (trunc_holds (C := C) G) (otp_secure_holds (C := C) G)

/-! ## One-time pad over a QKD-style abortable key (`KEY_ABORT G`)

Connects QKD protocols (`bb84_secure`, future `e91_secure`, …) directly to the one-time pad:
Alice and Bob drive key agreement through `KeyStart` and `Send`/`Receive`, and once Alice obtains
the key she masks her message and sends it on `AUTH1 G`; Bob unmasks once he has the key and the
ciphertext is delivered. Proved once for any `[ClassicalKernels C]` at error `0`. -/

protocol otp_abort where
  assumes key  : KEY_ABORT G
  assumes chan : AUTH1 G
  builds  sec  : SEC_ABORT G

  converter enc at A :=
    on out.KeyStart =>
      key.Start
      reply out.Started
    on out.Send m =>
      k <- key.Get
      when k is none: reply out.Sent false
      chan.Send (m + (k value))
      reply out.Sent true

  converter dec at B :=
    on out.KeyStart =>
      key.Start
      reply out.Started
    on out.Receive =>
      k <- key.Get
      when k is none: reply out.Got none
      x <- chan.Receive
      reply out.Got (x.map (· - (k value)))

claim otp_abort_secure : [ key : KEY_ABORT G, chan : AUTH1 G ] -[ otp_abort, 0 ]-> sec : SEC_ABORT G
where
  simulator sim :=
    state c : Option G := none
    on out.key.Look =>
      seen <- sec.Look
      reply out.key.Seen seen
    on out.key.ToAlice ok =>
      sec.ToAlice ok
      reply out.key.Done
    on out.key.ToBob ok =>
      sec.ToBob ok
      reply out.key.Done
    on out.chan.Read =>
      sent <- sec.Read
      when not sent: reply out.chan.Message none
      when c is none: c <-$ uniform G
      reply out.chan.Message (some (c value))
    on out.chan.Deliver =>
      sec.Deliver
      reply out.chan.Done

section proofAbort

variable [ACClassical.ClassicalKernels C]

/-- Ideal state of `otp_abort_secure`: simulator ciphertext `c` plus `SEC_ABORT`'s 3 fields. -/
abbrev AbortIdealS (G : Type) := Option G × KeyFlags × Option G × Bool × PUnit

/-- Real state of `otp_abort_secure`: `AUTH1`'s 2 fields plus `KEY_ABORT`'s 2 fields. -/
abbrev AbortRealS (G : Type) := Option G × Bool × G × KeyFlags × PUnit

/-- The normaliser: forgets the simulator's draw while nothing was sent. -/
def νA : AbortIdealS G → PMF (AbortIdealS G)
  | (c, f, s, d, u) => PMF.pure (if s.isSome then c else none, f, s, d, u)

/-- The coupling: same pad relation as `κG`, carrying `KeyFlags` identically. -/
def κA : AbortIdealS G → PMF (AbortRealS G)
  | (_, f, none, d, _) => (PMF.uniformOfFintype G).map fun k => (none, d, k, f, ⟨⟩)
  | (none, f, some m, d, _) => (PMF.uniformOfFintype G).map fun k => (some (m + k), d, k, f, ⟨⟩)
  | (some c, f, some m, d, _) => PMF.pure (some c, d, c - m, f, ⟨⟩)

/-- Availability blocker state map: forgets the unused simulator ciphertext `c` and keeps
`releaseKey`'s `ReleaseState`. -/
def abortBlockerMap : ReleaseState × Option G × PUnit → ReleaseState × PUnit
  | (st, _, _) => (st, ⟨⟩)

/-- **One-time pad over a QKD-style abortable key, proved once for every classical-kernel model**:
error `0`, standard axioms only. -/
theorem otp_abort_secure_holds : otp_abort_secure.statement (C := C) G := by
  refine AC.Secure.available_of_equiv (AC.secure_of_equiv _ ?sec) ?av
  case av =>
    rw [← AC.Converter.q_eq_q]
    apply Eq.trans; · fuse_q [otp_abort_secure, releaseKey, deliver1]
    apply Eq.symm; apply Eq.trans; · fuse_q [deliverSecAbort]
    apply Eq.symm; rw [AC.Converter.q_eq_q]
    refine ACLang.conv_equiv_of_map (abortBlockerMap G) ?_ ?_
    · simp [Eff.stackInit, Vals.append, releaseKey.init, deliver1.init, otp_abort_secure.sim.init,
        deliverSecAbort.init, abortBlockerMap]
    · intro j q v
      split_port j
      rcases v with ⟨st, c, ⟨⟩⟩
      fused_simp [releaseKey.handler.eq_def, deliver1.handler.eq_def,
        otp_abort_secure.sim.handler.eq_def, deliverSecAbort.handler.eq_def, abortBlockerMap]
      refine congrArg (Eff.ask _ _ ·) (funext fun seen => ?_)
      rcases h : releaseStep st seen with ⟨st', b, a⟩
      cases b <;> cases a <;>
        (simp only [← Eff.pure_eq, Function.comp_def, Eff.bind];
         rw [h];
         fused_simp [otp_abort_secure.sim.handler.eq_def];
         simp only [← Eff.pure_eq, Function.comp_def, Bind.bind, Eff.bind, Functor.map])
  case sec =>
    rw [← AC.Converter.q_eq_q]
    apply Eq.trans; · fuse_q [SEC_ABORT, otp_abort_secure]
    apply Eq.symm; apply Eq.trans; · fuse_q [KEY_ABORT, AUTH1, otp_abort]
    apply Eq.symm; congr 1
    rw [AC.Converter.q_eq_q]
    refine _root_.ACClassical.res_equiv_of_coupling _ _ _ _ (νA G) (κA G) ?_ ?_ ?_ ?_
    · simp [Eff.stackInit, Vals.append, otp_abort_secure.sim.init, SEC_ABORT.init, νA]
    · intro j q v
      rcases v with ⟨c, f, s, d, ⟨⟩⟩
      split_port j <;>
        fused_simp [SEC_ABORT.handler.eq_def, otp_abort_secure.sim.handler.eq_def, νA]
      · cases s <;> simp
      · rcases h : f.getA with ⟨ok, f'⟩
        cases ok <;> cases s <;> simp
      · cases s <;> simp
      · rcases h : f.getB with ⟨ok, f'⟩
        cases ok <;> cases s <;> cases d <;> simp
      · rcases h : f.look with ⟨seen, f'⟩
        cases s <;> simp
      · cases s <;> simp
      · cases s <;> simp
      · cases s <;> cases c <;> simp [Eff.interp]
      · cases s <;> simp
    · simp [Eff.stackInit, Vals.append, otp_abort_secure.sim.init, SEC_ABORT.init,
        KEY_ABORT.init, AUTH1.init, otp_abort.enc.init, otp_abort.dec.init, κA]
    · intro j q v
      rcases v with ⟨c, f, s, d, ⟨⟩⟩
      split_port j <;>
        fused_simp [SEC_ABORT.handler.eq_def, otp_abort_secure.sim.handler.eq_def,
          KEY_ABORT.handler.eq_def, AUTH1.handler.eq_def,
          otp_abort.enc.handler.eq_def, otp_abort.dec.handler.eq_def, νA, κA]
      · cases s <;> cases c <;> simp
      · rcases h : f.getA with ⟨ok, f'⟩
        cases ok
        · cases s <;> cases c <;> simp [h]
        · cases s with
          | none =>
            cases c <;> fused_simp [AUTH1.handler.eq_def, h, κA, Option.some_or]
          | some m =>
            cases c <;> fused_simp [AUTH1.handler.eq_def, h, κA, Option.some_or]
      · cases s <;> cases c <;> simp
      · rcases h : f.getB with ⟨ok, f'⟩
        cases ok
        · cases s <;> cases c <;> simp [h]
        · cases s with
          | none => cases c <;> cases d <;> fused_simp [AUTH1.handler.eq_def, h, κA]
          | some m =>
            cases c <;> cases d <;>
              fused_simp [AUTH1.handler.eq_def, h, κA, sub_sub_cancel, add_sub_cancel_right]
      · rcases h : f.look with ⟨seen, f'⟩
        cases s <;> cases c <;> simp [h]
      · cases s <;> cases c <;> simp
      · cases s <;> cases c <;> simp
      · cases s with
        | none => simp
        | some m =>
          cases c with
          | none =>
            fused_simp [κA]
            rw [← bind_uniform_equiv (Equiv.addLeft m)]
            simp [add_sub_cancel_left]
          | some c => simp
      · cases s <;> cases c <;> simp

end proofAbort

/-- info: 'ACOtp.Lang.otp_abort_secure_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms otp_abort_secure_holds

end ACOtp.Lang

end
