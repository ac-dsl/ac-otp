/-
# Composing pads

ac-core's composition theorems, on the pad.

* **`par`**: two pads side by side, each with its own key and channel.
* **`seq`**: a pad after a step that builds its key. The step is *key truncation*: from a key in
  `G × G`, each party keeps the first half; `frame` puts it beside `AUT`, and `seq` puts the pad
  after it.

**Blocking must line up.** `seq` needs the first step's blocker on the shared resource `[KEY, AUT]`
to be the pad's `βR`. A pair's blocker comes out of `frame` as `βKEY ‖ βAUT`, so the pad is restated
here with that blocker (`otp_constructs'`). Its availability then comes from security, by ac-core's
`Secure.available_of_equiv`: `sim ; βR ≈ βF` is one small converter simulation, far cheaper than the
direct availability proof of `Available.lean` (see `AGENTS.md`).
-/
import ACOtp.Secure

open CategoryTheory MonoidalCategory AC ACClassical KlPMF

noncomputable section

namespace ACOtp

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

/-! ## The pad, blocked as a pair -/

/-- Blocking `AUT`: a flush delivers. -/
@[reducible] def blockAUT : Converter (ChanE (Option G)) Deliver where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ := .call (.inr ()) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
    (.ret (det fun _ => (PUnit.unit, PUnit.unit)))

/-- Blocking `[KEY, AUT]`, as `frame` produces it. -/
abbrev blockPair := (Converter.id Interface.empty).par (blockAUT G)

/-- Blocking `SEC`, into the pair's blocked interface. -/
@[reducible] def blockF' : Converter (ChanE Bool) (Interface.empty ⊕ᵢ Deliver) where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer
    | .inl e => e.elim
    | .inr _ => .call (.inr ()) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
        (.ret (det fun _ => (PUnit.unit, PUnit.unit)))

/-- **The simulator commutes with blocking**: blocking after `sim` is blocking `SEC`, since `sim`
passes deliveries through. A simulation of converters, against every resource. -/
def simBlock : Converter.Hom ((sim G).comp (blockPair G)) blockF' where
  h := det fun _ => PUnit.unit
  init := by det_norm; rfl
  answer R := by
    rintro (e | _)
    · exact e.elim
    ac_norm [sim_deliver]
    refine hom_ext fun x => ?_
    simp only [kernel_comp, kernel_det, kernel_whiskerLeft, MonoidalCategory.whiskerLeft_comp,
      PMF.bind_bind, PMF.pure_bind]
    rfl

/-- **The pad, blocked as a pair**: availability from security (ac-core Thm 5.4). -/
theorem otp_constructs' :
    Constructs (assumed G) (otp G) (SEC G) (blockPair G) blockF' (sim G) (fun _ => 0) (fun _ => 0) :=
  Secure.available_of_equiv (otp_secure G) (simBlock G).equiv

/-- The same route for the pad as stated in `Secure.lean`: availability from security, against the
direct proof of `Available.lean`. -/
def simBlockR : Converter.Hom ((sim G).comp (blockR G)) blockF where
  h := det fun _ => PUnit.unit
  init := by det_norm; rfl
  answer R _ := by
    ac_norm [sim_deliver, blockR_answer]
    refine hom_ext fun x => ?_
    simp only [kernel_comp, kernel_det, kernel_whiskerLeft, MonoidalCategory.whiskerLeft_comp,
      PMF.bind_bind, PMF.pure_bind]
    rfl

theorem otp_available_of_secure :
    Available Set.univ (assumed G) (otp G) (SEC G) (blockR G) blockF (fun _ => 0) :=
  (Secure.available_of_equiv (otp_secure G) (simBlockR G).equiv).availability

/-! ## Key truncation -/

/-- Read a key in `G × G`, keep the first half. -/
@[reducible] def trunc : Converter (Read (G × G)) (Read G) where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ := .call () (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
    (.ret (det fun (p : PUnit × (G × G)) => (p.2.1, PUnit.unit)))

/-- Both parties truncate. -/
abbrev truncK := (trunc G).par (trunc G)

/-- The truncation's real world, as a stack of `attach`es. -/
abbrev truncRealR := attach ((truncK G).parL Interface.empty) (KEY (G × G)).toRes

/-- Its ideal world, as a stack of `attach`es. -/
abbrev truncIdealR := attach (Converter.parR (KeyH G) (Converter.id Interface.empty)) (KEY G).toRes

omit [AddCommGroup G] in
/-- The first half of a uniform pair is uniform. -/
theorem map_fst_uniform : (PMF.uniformOfFintype (G × G)).map Prod.fst = PMF.uniformOfFintype G := by
  simp only [PMF.map, bind_uniform_prod, Function.comp_apply, PMF.bind_const]
  exact PMF.bind_pure _

/-- Truncation, as a simulation: the real world keeps the pair, the ideal world its first half. -/
def truncReal_truncIdeal : Resource.Hom (truncRealR G) (truncIdealR G) where
  h := det fun s => (PUnit.unit, s.2.1)
  init := by
    det_norm
    refine ofKernel_ext fun u => ?_
    simp only [Function.comp_apply, ← map_fst_uniform G, PMF.map_comp, Function.comp_def]
    rfl
  step := by
    rintro ((_ | _) | e)
    case inr => exact e.elim
    all_goals ac_norm
    all_goals rfl

omit [AddCommGroup G] in
/-- Key truncation is perfectly secure. -/
theorem trunc_secure : Secure Set.univ (KEY (G × G)) (truncK G) (KEY G) (Converter.id Interface.empty)
    (fun _ => 0) := fun D _ => by
  rw [AC.dist, resource_equiv_iff.1 (equiv_of_hom (toRes_comp _ _) (toRes_comp _ _)
    (truncReal_truncIdeal G)).symm D, sub_self, abs_zero]

omit [AddCommGroup G] in
/-- **Key truncation**: from a key in `G × G`, a key in `G`, perfectly. No adversary is involved:
`KEY` has no ports for Eve. -/
theorem trunc_constructs : Constructs (KEY (G × G)) (truncK G) (KEY G)
    (Converter.id Interface.empty) (Converter.id Interface.empty) (Converter.id Interface.empty)
    (fun _ => 0) (fun _ => 0) :=
  Secure.available_of_equiv (trunc_secure G) (Converter.compIdHom _).equiv

/-! ## Composition -/

/-- **`seq`**: truncate the key beside `AUT` (`frame`), then run the pad. -/
theorem trunc_then_otp :
    Constructs ((KEY (G × G)).pair (AUT G)) (((truncK G).par (Converter.id (ChanH G))).comp (otp G))
      (SEC G) (blockPair G) blockF'
      ((sim G).comp ((Converter.id Interface.empty).par (Converter.id (ChanE (Option G)))))
      (fun _ => 0) (fun _ => 0) :=
  (ConstructsAgainst.seq
    ((trunc_constructs G).frame (AUT G) (blockAUT G) (𝒟a := Set.univ) (𝒟s := Set.univ))
    (otp_constructs' G)).mono subset_rfl subset_rfl (fun _ _ => by simp) (fun _ _ => by simp)

/-- **`par`**: two pads side by side. -/
theorem two_pads :
    Constructs ((assumed G).pair (assumed G)) ((otp G).par (otp G)) ((SEC G).pair (SEC G))
      ((blockR G).par (blockR G)) (blockF.par blockF) ((sim G).par (sim G))
      (fun _ => 0) (fun _ => 0) :=
  (ConstructsAgainst.par (otp_constructs G) (otp_constructs G)).mono subset_rfl subset_rfl
    (fun _ _ => by simp) (fun _ _ => by simp)

end ACOtp
