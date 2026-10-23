/-
# Running composite systems: the classical model's normal form

ac-helpers computes a composite's step down to morphisms of the model (`ac_unfold`, `equiv_of_hom`,
`ACHelpers/Core/Unfold.lean`). What is left here is the classical model's part, which belongs in
ac-classical (finding K1):

* `det_norm`: in `KlPMF`, a deterministic morphism is `det f`; this collapses a composite of them
  (structure maps, whiskerings, `eqToHom`) into one `det`, after which `rfl` decides most equations.
  Kernels (`ofKernel`, `unifK`) collapse with them into one `ofKernel`.
* `ac_norm` alternates `ac_unfold` and `det_norm` until neither applies, for stacks whose leaves ask
  questions.

Leaf definitions must be `@[reducible]`: a morphism `det (fun p : A × B => …)` whose type mentions
`(enc G).State` for a semireducible `enc` does not unify, at `simp`'s transparency, with one typed by
the state it unfolds to, and the `det` lemmas silently fail to fire (K2).
-/
import AC
import ACHelpers.Core.Unfold
import ACClassical.KlPMF

open CategoryTheory MonoidalCategory AC ACClassical KlPMF

noncomputable section

namespace ACOtp

/-! ## Deterministic morphisms, as one `det` -/

section det

variable {X Y Z W : KlPMF}

theorem det_ext {f g : X → Y} (h : ∀ x, f x = g x) : det f = det g := congrArg det (funext h)

theorem ofKernel_ext {f g : X → PMF Y} (h : ∀ x, f x = g x) : ofKernel f = ofKernel g :=
  congrArg ofKernel (funext h)

theorem det_id (X : KlPMF) : 𝟙 X = det id := rfl

theorem det_comp_det_assoc (f : X → Y) (g : Y → Z) (h : Z ⟶ W) :
    det f ≫ det g ≫ h = det (g ∘ f) ≫ h := by
  rw [← Category.assoc, det_comp_det]

theorem whiskerLeft_det (X : KlPMF) (f : Y → Z) :
    X ◁ det f = det (fun p : (X ⊗ Y : KlPMF) => ((p.1, f p.2) : (X ⊗ Z : KlPMF))) := by
  refine hom_ext fun p => ?_; simp [PMF.pure_bind]

theorem whiskerRight_det (f : X → Y) (Z : KlPMF) :
    det f ▷ Z = det (fun p : (X ⊗ Z : KlPMF) => ((f p.1, p.2) : (Y ⊗ Z : KlPMF))) := by
  refine hom_ext fun p => ?_; simp [PMF.pure_bind]

theorem assoc_hom_det (X Y Z : KlPMF) : (α_ X Y Z).hom =
    det (fun p : ((X ⊗ Y) ⊗ Z : KlPMF) => ((p.1.1, (p.1.2, p.2)) : (X ⊗ (Y ⊗ Z) : KlPMF))) := rfl

theorem assoc_inv_det (X Y Z : KlPMF) : (α_ X Y Z).inv =
    det (fun p : (X ⊗ (Y ⊗ Z) : KlPMF) => (((p.1, p.2.1), p.2.2) : ((X ⊗ Y) ⊗ Z : KlPMF))) := rfl

theorem lu_hom_det (X : KlPMF) : (λ_ X).hom = det (fun p : (𝟙_ KlPMF ⊗ X : KlPMF) => p.2) := rfl

theorem lu_inv_det (X : KlPMF) :
    (λ_ X).inv = det (fun x : X => ((PUnit.unit, x) : (𝟙_ KlPMF ⊗ X : KlPMF))) := rfl

theorem ru_hom_det (X : KlPMF) : (ρ_ X).hom = det (fun p : (X ⊗ 𝟙_ KlPMF : KlPMF) => p.1) := rfl

theorem ru_inv_det (X : KlPMF) :
    (ρ_ X).inv = det (fun x : X => ((x, PUnit.unit) : (X ⊗ 𝟙_ KlPMF : KlPMF))) := rfl

theorem braid_hom_det (X Y : KlPMF) : (β_ X Y).hom =
    det (fun p : (X ⊗ Y : KlPMF) => ((p.2, p.1) : (Y ⊗ X : KlPMF))) := rfl

theorem braid_inv_det (X Y : KlPMF) : (β_ X Y).inv =
    det (fun p : (Y ⊗ X : KlPMF) => ((p.2, p.1) : (X ⊗ Y : KlPMF))) := rfl

theorem unifK_eq (X : Type) [Fintype X] [Nonempty X] :
    unifK X = ofKernel fun _ => PMF.uniformOfFintype X := rfl

/-- A kernel after a deterministic map. -/
theorem det_comp_ofKernel (f : X → Y) (k : Y → PMF Z) : det f ≫ ofKernel k = ofKernel (k ∘ f) := by
  refine hom_ext fun p => ?_; simp [PMF.pure_bind]

theorem det_comp_ofKernel_assoc (f : X → Y) (k : Y → PMF Z) (h : Z ⟶ W) :
    det f ≫ ofKernel k ≫ h = ofKernel (k ∘ f) ≫ h := by
  rw [← Category.assoc, det_comp_ofKernel]

/-- A deterministic map after a kernel. -/
theorem ofKernel_comp_det (k : X → PMF Y) (f : Y → Z) :
    ofKernel k ≫ det f = ofKernel (fun x => (k x).map f) := by
  refine hom_ext fun p => ?_; simp [PMF.map, Function.comp_def]

theorem ofKernel_comp_det_assoc (k : X → PMF Y) (f : Y → Z) (h : Z ⟶ W) :
    ofKernel k ≫ det f ≫ h = ofKernel (fun x => (k x).map f) ≫ h := by
  rw [← Category.assoc, ofKernel_comp_det]

theorem ofKernel_comp_ofKernel (f : X → PMF Y) (g : Y → PMF Z) :
    ofKernel f ≫ ofKernel g = ofKernel (fun x => (f x).bind g) := rfl

theorem whiskerLeft_ofKernel (X : KlPMF) (k : Y → PMF Z) :
    X ◁ ofKernel k = ofKernel (fun p : (X ⊗ Y : KlPMF) =>
      (k p.2).map fun z => ((p.1, z) : (X ⊗ Z : KlPMF))) := by
  refine hom_ext fun p => ?_; simp [PMF.map, Function.comp_def]

theorem whiskerRight_ofKernel (k : X → PMF Y) (Z : KlPMF) :
    ofKernel k ▷ Z = ofKernel (fun p : (X ⊗ Z : KlPMF) =>
      (k p.1).map fun y => ((y, p.2) : (Y ⊗ Z : KlPMF))) := by
  refine hom_ext fun p => ?_; simp [PMF.map, Function.comp_def]

end det

/-- **Collapse** a composite of deterministic maps and kernels into one `det` or one `ofKernel`. -/
macro "det_norm" : tactic => `(tactic| simp only [det_id, eqToHom_refl, whiskerLeft_det,
  whiskerRight_det, assoc_hom_det, assoc_inv_det, lu_hom_det, lu_inv_det, ru_hom_det, ru_inv_det,
  braid_hom_det, braid_inv_det, det_comp_det_assoc, det_comp_det, det_comp_ofKernel_assoc,
  det_comp_ofKernel, ofKernel_comp_det_assoc, ofKernel_comp_ofKernel, ofKernel_comp_det, whiskerLeft_ofKernel,
  whiskerRight_ofKernel, unifK_eq, Category.assoc, Prog.eval_ret])

/-- **Unfold and collapse**, alternately, until neither applies: each `det_norm` exposes the
programs of the next layer of leaves to `ac_unfold`. -/
syntax (name := acNorm) "ac_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ac_norm $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| repeat (first | ac_unfold [$ls,*] | det_norm))

end ACOtp
