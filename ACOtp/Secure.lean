/-
# Security of the one-time pad

`Secure Set.univ [KEY, AUT] otp SEC sim 0`, then its 2-cell form.

**The proof.** The ideal and the real world have different states, and what relates them is a
coupling, `c = m + k`. In `KlPMF` a morphism is a Markov kernel, so ac-core's simulation
(`Resource.Hom`, a state map that commutes with every step) is already a *stochastic* simulation:
the coupling is a kernel from ideal states to real ones. No extension of `≈` is needed.

A simulation must commute at *every* state, reachable or not, and the ideal world has a state no
simulation handles: `c` drawn while nothing was sent (unreachable, since `sim` draws only after `SEC`
says something was sent). So the coupling is a simulation *up to an invariant* (`Resource.HomOn`),
with the normaliser "nothing sent, no `c`", into a flat real world, which a deterministic simulation
relates to the real one:

    ideal  ─(h₁ up to I)⟶  realF  ─h₂⟶  real

`h₁` is the pad; `h₂` is bookkeeping (`ac_unfold`, `det_norm`, `rfl`).
-/
import ACOtp.Available

open CategoryTheory MonoidalCategory AC ACClassical KlPMF

noncomputable section

namespace ACOtp

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

/-- The honest and adversarial ports of both worlds. -/
abbrev HE := ChanH G ⊕ᵢ (Interface.empty ⊕ᵢ ChanE (Option G))

/-! ## The real world -/

/-- **The real world, flat**: the key, the ciphertext if sent, and whether it was delivered. -/
abbrev realF : Converter Interface.empty (HE G) := Resource.toConv
  { State := .of (G × Option G × Bool)
    init := ofKernel fun _ => (PMF.uniformOfFintype G).map fun k => (k, none, false)
    step
      | .inl (.inl _) => det fun (p : G × (G × Option G × Bool)) =>
          (PUnit.unit, (p.2.1, p.2.2.1.or (some (p.1 + p.2.1)), p.2.2.2))
      | .inl (.inr _) => det fun (p : PUnit × (G × Option G × Bool)) =>
          ((if p.2.2.2 then p.2.2.1 else none).map (· - p.2.1), p.2)
      | .inr (.inl e) => e.elim
      | .inr (.inr (.inl _)) => det fun (p : PUnit × (G × Option G × Bool)) => (p.2.2.1, p.2)
      | .inr (.inr (.inr _)) => det fun (p : PUnit × (G × Option G × Bool)) =>
          (PUnit.unit, (p.2.1, p.2.2.1, p.2.2.2 || p.2.2.1.isSome)) }

/-- `h₂`: the flat real world is the real world, up to where the units sit. -/
def realF_real : Resource.Hom (realF G).toRes (real G).toRes where
  h := det fun s => (((PUnit.unit, PUnit.unit), PUnit.unit), (PUnit.unit, ((s.2.1, s.2.2), (s.1, PUnit.unit))))
  init := by
    refine hom_ext fun u => ?_
    simp [PMF.map, PMF.bind_bind, PMF.pure_bind]
  step := by
    rintro ((_ | _) | (e | (_ | _)))
    case inr.inl => exact e.elim
    all_goals ac_unfold [enc_answer, dec_answer]
    all_goals det_norm
    all_goals rfl

/-! ## The pad -/

/-- **The coupling**, from the ideal world's state (`sim`'s `c`, `SEC`'s message, delivered or
not). Before Eve has seen anything, the key is uniform and independent; once she has seen `c` for
the message `m`, the key is `c - m`. -/
def couple (s : Option G × (Option G × Bool)) : PMF (G × Option G × Bool) :=
  match s.2.1, s.1 with
  | none, _ => (PMF.uniformOfFintype G).map fun k => (k, none, s.2.2)
  | some m, none => (PMF.uniformOfFintype G).map fun k => (k, some (m + k), s.2.2)
  | some m, some c => PMF.pure (c - m, some c, s.2.2)

/-- **The one-time pad.** The ideal world is simulated by the flat real world through the coupling,
up to the normaliser "nothing sent, no `c`": `sim` draws only once `SEC` says something was sent,
so a `c` without a message is unreachable, and no simulation could map it. -/
def ideal_realF : Resource.HomOn (ideal G).toRes (realF G).toRes where
  I := det fun s => (if s.2.1.isSome then s.1 else none, s.2)
  h := ofKernel (couple G)
  init_I := by det_norm; rfl
  init := by det_norm; exact ofKernel_ext fun _ => rfl
  step_I := by
    rintro ((_ | _) | (e | (_ | _)))
    case inr.inl => exact e.elim
    all_goals ac_unfold [sim_tap, sim_deliver]
    all_goals det_norm
    all_goals first
      | (refine det_ext fun ⟨x, c, s, r⟩ => ?_; rcases s with _ | m <;> rfl)
      | (refine ofKernel_ext fun ⟨x, c, s, r⟩ => ?_
         rcases c with _ | c <;> rcases s with _ | m <;>
           simp [PMF.map_comp, PMF.pure_map, Function.comp_def])
  step := by
    rintro ((_ | _) | (e | (_ | _)))
    case inr.inl => exact e.elim
    all_goals ac_unfold [sim_tap, sim_deliver]
    all_goals det_norm
    all_goals refine ofKernel_ext fun ⟨x, c, s, r⟩ => ?_
    all_goals rcases s with _ | m <;> simp [couple, PMF.map_comp, Function.comp_def]
    all_goals rcases c with _ | c <;> simp [PMF.map_comp, PMF.pure_map, Function.comp_def]
    -- the pad: Eve sees `c = m + k`, uniform because `k` is
    all_goals simp only [PMF.map, Function.comp_def]
    all_goals rw [← bind_uniform_equiv (Equiv.addLeft m)]
    all_goals simp

/-! ## Security -/

/-- **The two worlds are equal** in `Sys KlPMF`. -/
theorem ideal_equiv_real : ideal G ≈ real G :=
  (equiv_of_homOn rfl rfl (ideal_realF G)).trans (equiv_of_hom rfl rfl (realF_real G))

/-- **The one-time pad is perfectly secure**: against every distinguisher, `sim` makes the ideal
world exactly the real one. -/
theorem otp_secure : Secure Set.univ (assumed G) (otp G) (SEC G) (sim G) (fun _ => 0) :=
  fun D _ => by rw [AC.dist, resource_equiv_iff.1 (ideal_equiv_real G) D, sub_self, abs_zero]

/-- **The same, as a 2-cell** of `coPara(SysQ KlPMF)`, every simulator admissible: from the ideal
world `SEC̄` to the real world `[KEY, AUT]̄ ≫ otp`. -/
def otp_cell : Resource.bar (S := ⊤) (SEC G) ⟶ Resource.bar (assumed G) ≫ CoPara.ofHom (otp G).q :=
  Secure.cell trivial (otp_secure G)

/-! ## An eager simulator

`simE` draws `c` when it is prepared, not on the first tap. It is as good a simulator, but no
simulation (`Resource.Hom`) proves it: from a state where nothing was sent, the ideal world holds a
`c` that the coupling would have to tie to the key, and a later send ties the key to it, while the
real side's key stays independent of the state it started from. Up to the normaliser "nothing sent,
redraw `c`", a kernel, it is a simulation. -/

/-- **The eager simulator**: `c` is drawn at preparation; a tap shows it once something was sent. -/
@[reducible] def simE : Converter (ChanE Bool) (Interface.empty ⊕ᵢ ChanE (Option G)) where
  State := .of G
  init := unifK G
  answer
    | .inl e => e.elim
    | .inr (.inl _) =>
        .call (.inl ()) (.of G) (det fun (p : PUnit × G) => (p.2, PUnit.unit))
          (.ret (det fun (p : G × Bool) => (if p.2 then some p.1 else none, p.1)))
    | .inr (.inr _) =>
        .call (.inr ()) (.of G) (det fun (p : PUnit × G) => (p.2, PUnit.unit))
          (.ret (det fun (p : G × PUnit) => (PUnit.unit, p.1)))

omit [AddCommGroup G] in
theorem simE_tap (j) : (simE G).answer (.inr (.inl j)) =
    .call (.inl ()) (.of G) (det fun (p : PUnit × G) => (p.2, PUnit.unit))
      (.ret (det fun (p : G × Bool) => (if p.2 then some p.1 else none, p.1))) := rfl

omit [AddCommGroup G] in
theorem simE_deliver (j) : (simE G).answer (.inr (.inr j)) =
    .call (.inr ()) (.of G) (det fun (p : PUnit × G) => (p.2, PUnit.unit))
      (.ret (det fun (p : G × PUnit) => (PUnit.unit, p.1))) := rfl

/-- The ideal world with the eager simulator. -/
abbrev idealE := (SEC G).comp (Converter.parR (ChanH G) (simE G))

/-- The coupling, for the eager simulator: before a send, the key is uniform and independent of
`c`; after one, it is `c - m`. -/
def coupleE (s : G × (Option G × Bool)) : PMF (G × Option G × Bool) :=
  match s.2.1 with
  | none => (PMF.uniformOfFintype G).map fun k => (k, none, s.2.2)
  | some m => PMF.pure (s.1 - m, some s.1, s.2.2)

/-- **The pad, with the eager simulator**, up to the normaliser "nothing sent, redraw `c`". -/
def idealE_realF : Resource.HomOn (idealE G).toRes (realF G).toRes where
  I := ofKernel fun s => if s.2.1.isSome then PMF.pure s
    else (PMF.uniformOfFintype G).map fun c => (c, s.2)
  h := ofKernel (coupleE G)
  init_I := by det_norm; exact ofKernel_ext fun _ => by simp [Function.comp_def]
  init := by det_norm; exact ofKernel_ext fun _ => by simp [coupleE, Function.comp_def]
  step_I := by
    rintro ((_ | _) | (e | (_ | _)))
    case inr.inl => exact e.elim
    all_goals ac_unfold [simE_tap, simE_deliver]
    all_goals det_norm
    all_goals refine ofKernel_ext fun ⟨x, c, s, r⟩ => ?_
    all_goals rcases s with _ | m <;> simp [PMF.map_comp, PMF.pure_map, Function.comp_def]
    all_goals rfl
  step := by
    rintro ((_ | _) | (e | (_ | _)))
    case inr.inl => exact e.elim
    all_goals ac_unfold [simE_tap, simE_deliver]
    all_goals det_norm
    all_goals refine ofKernel_ext fun ⟨x, c, s, r⟩ => ?_
    all_goals rcases s with _ | m <;> simp [coupleE, PMF.map_comp, PMF.pure_map, Function.comp_def]
    -- the pad: a send ties the key to `c`, uniform because `c` is
    all_goals simp only [PMF.map, Function.comp_def]
    all_goals rw [← bind_uniform_equiv (Equiv.addLeft x)]
    all_goals simp

/-- **The one-time pad is perfectly secure with the eager simulator.** -/
theorem otp_secure_eager : Secure Set.univ (assumed G) (otp G) (SEC G) (simE G) (fun _ => 0) :=
  fun D _ => by
    rw [AC.dist, resource_equiv_iff.1 ((equiv_of_homOn rfl rfl (idealE_realF G)).trans
      (equiv_of_hom rfl rfl (realF_real G))) D, sub_self, abs_zero]

/-! ## The construction -/

/-- **`[KEY, AUT] --otp--> SEC`, at error `0`**, for availability and security, against every
distinguisher. -/
theorem otp_constructs :
    Constructs (assumed G) (otp G) (SEC G) (blockR G) blockF (sim G) (fun _ => 0) (fun _ => 0) :=
  ⟨otp_available G, otp_secure G⟩

/-- The claim for bit strings, xor as `+`. -/
theorem otp_constructs_bits (n : ℕ) :
    Constructs (assumed (Bits n)) (otp (Bits n)) (SEC (Bits n)) (blockR (Bits n)) blockF
      (sim (Bits n)) (fun _ => 0) (fun _ => 0) :=
  otp_constructs (Bits n)

end ACOtp
