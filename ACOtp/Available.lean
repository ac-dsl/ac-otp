/-
# Availability of the one-time pad

With Eve's ports blocked (her only act is to deliver), the real world is the ideal one:
`Available Set.univ [KEY, AUT] otp SEC blockR blockF 0`.

One deterministic simulation does it, from the blocked real world to the blocked ideal world: the
key and the ciphertext map to the message `ct - k`. `ac_unfold` and `det_norm` turn each step into
one `det`, and the rest is `m + k - k = m`. Availability also follows from security, since `sim`
commutes with blocking: `Compose.lean` (`otp_available_of_secure`) proves it that way, at a tenth of
the cost.
-/
import ACOtp.Defs
import ACOtp.Run

open CategoryTheory MonoidalCategory AC ACClassical KlPMF

noncomputable section

namespace ACOtp

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

/-- The blocked real world. -/
abbrev realBlocked := ((assumed G).comp ((otp G).parL _)).comp (Converter.parR (ChanH G) (blockR G))

/-- The blocked ideal world. -/
abbrev idealBlocked := (SEC G).comp (Converter.parR (ChanH G) blockF)

/-- **Decryption, as a simulation**: the blocked real world is the blocked ideal world, reading the
ciphertext as the message `ct - k`. -/
def realBlocked_idealBlocked : Resource.Hom (realBlocked G).toRes (idealBlocked G).toRes where
  h := det fun s => (PUnit.unit, (s.2.2.2.1.1.map (· - s.2.2.2.2.1), s.2.2.2.1.2))
  init := by
    det_norm
    refine hom_ext fun u => ?_
    simp only [PMF.map_comp, Function.comp_def, kernel_ofKernel, kernel_det, Option.map_none]
    exact PMF.map_const _ _
  step := by
    rintro ((_ | _) | _)
    all_goals ac_unfold [enc_answer, dec_answer, blockR_answer, blockF_answer]
    all_goals det_norm
    all_goals refine det_ext fun ⟨x, s⟩ => ?_
    all_goals rcases s with ⟨_, _, _, ⟨_ | ct, r⟩, k, _⟩ <;> cases r
    all_goals first | rfl | simp

/-- **The one-time pad is available**: with nobody attacking, it is exactly a secure channel. -/
theorem otp_available :
    Available Set.univ (assumed G) (otp G) (SEC G) (blockR G) blockF (fun _ => 0) := fun D _ => by
  rw [AC.dist, resource_equiv_iff.1 (equiv_of_hom rfl rfl (realBlocked_idealBlocked G)) D, sub_self,
    abs_zero]

end ACOtp
