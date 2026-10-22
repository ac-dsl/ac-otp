/-
# Security of the one-time pad

`Secure Set.univ [KEY, AUT] otp SEC sim 0`, then its 2-cell form.

**The proof.** The ideal and the real world have different states, and what relates them is a
coupling, `c = m + k`. In `KlPMF` a morphism is a Markov kernel, so ac-core's simulation
(`Resource.Hom`, a state map that commutes with every step) is already a *stochastic* simulation:
the coupling is a kernel from ideal states to real ones. No extension of `≈` is needed.

A simulation must commute at *every* state, reachable or not, and the ideal world has a state no
simulation handles: `c` drawn while nothing was sent (unreachable, since `sim` draws only after `SEC`
says something was sent). So the coupling is stated between two flat resources whose state types
rule it out, and each is related to its world by a deterministic simulation:

    ideal  ⟵h₁─  idealF  ─h₂⟶  realF  ─h₃⟶  real

`h₁` and `h₃` are bookkeeping (`ac_unfold`, `det_norm`, `rfl`); `h₂` is the pad.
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

/-- The real world, as a stack of `attach`es. -/
abbrev realR := attach ((otp G).parL _) (attach (Converter.relay (Relabel.mid _ _ _ _))
  (attach (Converter.parR _ (AUT G)) (attach ((KEY G).parL Interface.empty)
    (Converter.relay (Relabel.leftUnitorInv Interface.empty)).toRes)))

theorem real_toRes : (real G).toRes = realR G := by
  rw [real, assumed, Converter.pair, toRes_comp, toRes_comp, toRes_comp, toRes_comp]

/-- `h₃`: the flat real world is the real world, up to where the units sit. -/
def realF_real : Resource.Hom (realF G).toRes (realR G) where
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

/-! ## The ideal world -/

/-- What Eve sees on a tap of the flat ideal world: nothing before a send; after one, `c`, drawn
the first time. -/
def tapF (p : PUnit × (Option (G × Option G) × Bool)) :
    PMF (Option G × (Option (G × Option G) × Bool)) :=
  match p.2.1 with
  | none => PMF.pure (none, p.2)
  | some (_, some c) => PMF.pure (some c, p.2)
  | some (m, none) => (PMF.uniformOfFintype G).map fun c => (some c, (some (m, some c), p.2.2))

/-- **The ideal world, flat**: the message and, once tapped, the `c` shown for it; and whether it
was delivered. No `c` without a message. -/
abbrev idealF : Converter Interface.empty (HE G) := Resource.toConv
  { State := .of (Option (G × Option G) × Bool)
    init := det fun _ => (none, false)
    step
      | .inl (.inl _) => det fun (p : G × (Option (G × Option G) × Bool)) =>
          (PUnit.unit, (p.2.1.or (some (p.1, none)), p.2.2))
      | .inl (.inr _) => det fun (p : PUnit × (Option (G × Option G) × Bool)) =>
          ((if p.2.2 then p.2.1 else none).map Prod.fst, p.2)
      | .inr (.inl e) => e.elim
      | .inr (.inr (.inl _)) => ofKernel (tapF G)
      | .inr (.inr (.inr _)) => det fun (p : PUnit × (Option (G × Option G) × Bool)) =>
          (PUnit.unit, (p.2.1, p.2.2 || p.2.1.isSome)) }

/-- The ideal world, as a stack of `attach`es. -/
abbrev idealR := attach (Converter.parR (ChanH G) (sim G)) (SEC G).toRes

omit [AddCommGroup G] in
theorem ideal_toRes : (ideal G).toRes = idealR G := by
  rw [ideal, toRes_comp]

/-- `h₁`: the flat ideal world is the ideal world: `c` moves to the simulator, the message to
`SEC`. -/
def idealF_ideal : Resource.Hom (idealF G).toRes (idealR G) where
  h := det fun s => (s.1.bind Prod.snd, (s.1.map Prod.fst, s.2))
  init := by det_norm; rfl
  step := by
    rintro ((_ | _) | (e | (_ | _)))
    case inr.inl => exact e.elim
    all_goals ac_unfold [sim_tap, sim_deliver]
    all_goals det_norm
    case inr.inr.inl =>
      refine ofKernel_ext fun ⟨u, s, r⟩ => ?_
      rcases s with _ | ⟨m, _ | c⟩ <;> simp [tapF, PMF.map_comp, PMF.pure_map, Function.comp_def]
    all_goals refine det_ext fun ⟨x, s, r⟩ => ?_
    all_goals rcases s with _ | ⟨m, c⟩ <;> cases r <;> rfl

/-! ## The pad -/

/-- **The coupling.** Before Eve has seen anything, the key is uniform and independent; once she has
seen `c` for the message `m`, the key is `c - m`. -/
def couple (s : Option (G × Option G) × Bool) : PMF (G × Option G × Bool) :=
  match s.1 with
  | none => (PMF.uniformOfFintype G).map fun k => (k, none, s.2)
  | some (m, none) => (PMF.uniformOfFintype G).map fun k => (k, some (m + k), s.2)
  | some (m, some c) => PMF.pure (c - m, some c, s.2)

/-- Relabelling a uniform draw by a bijection changes nothing. -/
theorem map_uniform_equiv {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (f : Y → Z) :
    (PMF.uniformOfFintype X).map (f ∘ e) = (PMF.uniformOfFintype Y).map f := by
  simp only [PMF.map]
  exact bind_uniform_equiv e (PMF.pure ∘ f)

/-- `h₂`: **the one-time pad.** The flat ideal world is simulated by the flat real world, through
the coupling. -/
def idealF_realF : Resource.Hom (idealF G).toRes (realF G).toRes where
  h := ofKernel (couple G)
  init := by det_norm; exact ofKernel_ext fun _ => rfl
  step := by
    rintro ((_ | _) | (e | (_ | _)))
    case inr.inl => exact e.elim
    all_goals det_norm
    all_goals refine ofKernel_ext fun ⟨x, s, r⟩ => ?_
    all_goals rcases s with _ | ⟨m, _ | c⟩ <;>
      simp [couple, tapF, PMF.map_comp, PMF.pure_map, Function.comp_def]
    -- the pad: Eve sees `c = m + k`, uniform because `k` is
    all_goals simp only [PMF.map, Function.comp_def]
    all_goals rw [← bind_uniform_equiv (Equiv.addLeft m)]
    all_goals simp

/-! ## Security -/

/-- **The two worlds are equal** in `Sys KlPMF`. -/
theorem ideal_equiv_real : ideal G ≈ real G :=
  Converter.Equiv.trans
    (Converter.Equiv.trans (Converter.Equiv.symm (equiv_of_hom rfl (ideal_toRes G) (idealF_ideal G)))
      (equiv_of_hom rfl rfl (idealF_realF G)))
    (equiv_of_hom rfl (real_toRes G) (realF_real G))

/-- **The one-time pad is perfectly secure**: against every distinguisher, `sim` makes the ideal
world exactly the real one. -/
theorem otp_secure : Secure Set.univ (assumed G) (otp G) (SEC G) (sim G) (fun _ => 0) :=
  fun D _ => by rw [AC.dist, resource_equiv_iff.1 (ideal_equiv_real G) D, sub_self, abs_zero]

/-- **The same, as a 2-cell** of `coPara(SysQ KlPMF)`, every simulator admissible: from the ideal
world `SEC̄` to the real world `[KEY, AUT]̄ ≫ otp`. -/
def otp_cell : Resource.bar (S := ⊤) (SEC G) ⟶ Resource.bar (assumed G) ≫ CoPara.ofHom (otp G).q :=
  Secure.cell trivial (otp_secure G)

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
