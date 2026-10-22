/-
# Running composite systems, by hand

What ac-core does not provide and a concrete proof needs: a way to compute the step of a
composite resource (a stack of `comp`, `parL`, `parR`, `relay`, `pair`), in the classical model.

**Why this file exists** (findings, see `AGENTS.md`). ac-core's composites are `@[reducible]`, and
its `run` lemmas are stated on projections (`α.answer`, `R.step`). With `simp`'s default projection
reduction, a concrete `(α.comp β).answer k` is reduced to its field before `run_subst` can match, and
the computation stalls on `eval (subst …)`; unfolding everything instead exceeds the recursion depth.
So the computation is done in two passes:

* `ac_unfold`: `simp` with `proj := false`, the core's `run` lemmas, and the projections below as
  equations. It turns a step into a composite of morphisms of `C`.
* `det_norm`: in `KlPMF`, a deterministic morphism is `det f`; this collapses a composite of them
  (structure maps, whiskerings, `eqToHom`) into one `det`, after which `rfl` decides most equations.
  Kernels (`ofKernel`, `unifK`) collapse with them into one `ofKernel`.
* `ac_norm` alternates the two until neither applies, for stacks whose leaves ask questions.

Leaf definitions must be `@[reducible]`: a morphism `det (fun p : A × B => …)` whose type mentions
`(enc G).State` for a semireducible `enc` does not unify, at `simp`'s transparency, with one typed by
the state it unfolds to, and the `det` lemmas silently fail to fire.
-/
import AC
import ACClassical.KlPMF

open CategoryTheory MonoidalCategory AC ACClassical KlPMF

noncomputable section

namespace ACOtp

/-! ## Simulations of resources give `≈` -/

/-- A simulation between resources `R` and `R'` that are `W.toRes` and `W'.toRes` gives
`W ≈ W'`. Stating the simulation on `R`, `R'`, stacks of `attach`es, is what lets `ac_unfold`
compute their steps. -/
theorem equiv_of_hom {Q : Interface KlPMF} {W W' : Converter Interface.empty Q} {R R' : Resource Q}
    (hW : W.toRes = R) (hW' : W'.toRes = R') (H : Resource.Hom R R') : W ≈ W' :=
  resource_equiv_iff.2 fun D => by rw [obs_comp, obs_comp, hW, hW']; exact (H.under D).obs_eq

/-! ## Projections, as equations -/

section proj

variable {C : Type*} [Category C] [MonoidalCategory C] {P Q S : Interface C}

theorem comp_answer (α : Converter P Q) (β : Converter Q S) (k : S.Port) :
    (α.comp β).answer k = ((subst α.answer (β.answer k)).precomp
      (α_ (S.In k) β.State α.State).inv).comp (.ret (α_ (S.Out k) β.State α.State).hom) := rfl

theorem relay_answer (m : Relabel P Q) (j : Q.Port) : (Converter.relay m).answer j =
    .call (m.f j) (𝟙_ C) ((ρ_ (Q.In j)).hom ≫ eqToHom (m.hIn j) ≫ (λ_ _).inv)
      (.ret ((λ_ _).hom ≫ eqToHom (m.hOut j).symm ≫ (ρ_ (Q.Out j)).inv)) := rfl

theorem toRes_step (W : Converter Interface.empty Q) (i : Q.Port) :
    W.toRes.step i = (W.answer i).eval := rfl

theorem toConv_answer (R : Resource Q) (i : Q.Port) : R.toConv.answer i = .ret (R.step i) := rfl

theorem attach_step' (α : Converter P Q) (R : Resource P) (j : Q.Port) :
    (attach α R).step j = (α_ (Q.In j) α.State R.State).inv ≫ run R (α.answer j) ≫
      (α_ (Q.Out j) α.State R.State).hom := rfl

theorem restrictL_step {P' : Interface C} (R : Resource (P ⊕ᵢ P')) (i : P.Port) :
    R.restrictL.step i = R.step (.inl i) := rfl

theorem restrictR_step {P' : Interface C} (R : Resource (P ⊕ᵢ P')) (i : P'.Port) :
    R.restrictR.step i = R.step (.inr i) := rfl

end proj

section ports

variable {C : Type*} [Category C] [MonoidalCategory C] (H E H' E' : Interface C)

omit [Category C] [MonoidalCategory C] in
theorem mid_f_ll (h : H.Port) : (Relabel.mid H E H' E').f (.inl (.inl h)) = .inl (.inl h) := rfl
omit [Category C] [MonoidalCategory C] in
theorem mid_f_lr (h : H'.Port) : (Relabel.mid H E H' E').f (.inl (.inr h)) = .inr (.inl h) := rfl
omit [Category C] [MonoidalCategory C] in
theorem mid_f_rl (e : E.Port) : (Relabel.mid H E H' E').f (.inr (.inl e)) = .inl (.inr e) := rfl
omit [Category C] [MonoidalCategory C] in
theorem mid_f_rr (e : E'.Port) : (Relabel.mid H E H' E').f (.inr (.inr e)) = .inr (.inr e) := rfl

end ports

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

/-- **Unfold a step** of a stack of converters on a resource into morphisms of the model: the
core's `run` lemmas, with projections kept as equations (`proj := false`, see the header). Extra
lemmas (the leaves' answers) go in the brackets. -/
syntax (name := acUnfold) "ac_unfold" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ac_unfold $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| simp (config := { proj := false }) only [attach_step', comp_answer, relay_answer,
      toRes_step, toConv_answer, parL_answer_inl, parL_answer_inr, parR_answer_inl, parR_answer_inr,
      restrictL_step, restrictR_step, run_embedL, run_embedR, run_pass, run_call, run_ret, run_comp,
      run_precomp, run_subst, run_whiskerLeft, Prog.eval_ret, Converter.par, Resource.toConv_toRes,
      mid_f_ll, mid_f_lr, mid_f_rl, mid_f_rr, $ls,*])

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
