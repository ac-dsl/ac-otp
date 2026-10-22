/-
# The one-time pad in ac-lang

The same claim as `Secure.lean`, written in the language; the only file of this repo that imports
`ACLang`. The specification is 90 lines against `Defs.lean`'s 230, and it elaborated as written,
but for the blocking of `KEY` (below).

**Its statement is not phase 3's.** `otp_secure.statement` has the same shape as `otp_constructs`
(checked below by `rfl`): `[KEY, AUT]` paired by the core's `pair`, the protocol, `SEC`, the blockers
side by side, the simulator behind a relay, errors `0`. But its systems are the generated ones: faces
are `CIface`s with inductive ports (`SEC.A.Tag.Send`), each resource is its handler's resource
behind a relay (`N.res.toConv.comp (relay (sumRelabel …))`), each party a compiled handler. So it is
neither `rfl` nor `of_equiv` to phase 3, and relating the two, or proving it directly, means
computing a generated world's steps.

**That computation goes through, at a price** (`AGENTS.md`, K3, L3, L4). What was missing is the
classical model's reading of a generated converter run against an arbitrary resource; a prototype is
below (`kernel_run_answer`: ~70 lines, ~160 with the morphism-level forms `Run.lean`'s tactics
need; 11k heartbeats in all). With it, the first simulation of the security proof holds on the generated systems
(`idealFG_idealG`), at 114k heartbeats and ~10 s against 7.3k and ~1 s by hand; the rest of the proof
is the same bookkeeping, not done here. No claim of the language is proved anywhere in the stack yet.
-/
import ACLang
import ACClassical.KlPMF
import ACClassical.Eff
import ACOtp.Run

open AcSpec ACLang ACClassical.KlPMF

noncomputable section

/-! ## Toward a proof: classical code, run against a resource

A prototype of what ac-classical lacks (`AGENTS.md`, K3): the classical model's reading of a
generated *converter* run against an arbitrary resource (`kernel_run_answer`, by induction on `Eff`,
as ac-classical's `kernel_toProg`), with morphism-level forms for `Run.lean`'s tactics. It belongs in
ac-classical; it is here so that this repo imports nothing it should not. -/

namespace ACOtp.LangRun

open CategoryTheory MonoidalCategory AC ACLang ACClassical KlPMF

variable {I : CIface KlPMF} (R : Resource I.iface)

/-- Classical code asking `I`, run against `R`: a draw is uniform, a question is `R`'s step. -/
def runE {α : Type} : Eff I α → R.State → PMF (α × R.State)
  | .pure a, s => PMF.pure (a, s)
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k, s =>
      (PMF.uniformOfFintype X).bind fun x => runE (k x) s
  | .ask i q k, s =>
      (kernel (R.step i) ((q, s) : (_ ⊗ _ : KlPMF))).bind fun p => runE (k p.1) p.2

@[simp] theorem runE_pure {α : Type} (a : α) (s : R.State) :
    runE R (pure a : Eff I α) s = PMF.pure (a, s) := rfl

@[simp] theorem runE_bind {α β : Type} (c : Eff I α) (f : α → Eff I β) (s : R.State) :
    runE R (c >>= f) s = (runE R c s).bind fun p => runE R (f p.1) p.2 := by
  induction c generalizing s with
  | pure a => simp [runE, PMF.pure_bind]
  | draw X k ih => simp only [Eff.draw_bind, runE, ih, PMF.bind_bind]
  | ask i q k ih => simp only [Eff.ask_bind, runE, ih, PMF.bind_bind]

@[simp] theorem runE_map {α β : Type} (f : α → β) (c : Eff I α) (s : R.State) :
    runE R (f <$> c) s = (runE R c s).map fun p => (f p.1, p.2) := by
  rw [← bind_pure_comp, runE_bind]
  simp [PMF.map, Function.comp_def]

@[simp] theorem runE_query (i : I.Port) (q : I.Q i) (s : R.State) :
    runE R (Eff.query i q) s = kernel (R.step i) ((q, s) : (_ ⊗ _ : KlPMF)) := by
  simp [Eff.query, runE, PMF.bind_pure]

@[simp] theorem runE_uniform (X : Type) [Fintype X] [Nonempty X] [CanHold KlPMF X] (s : R.State) :
    runE R (Eff.uniform (I := I) X) s = (PMF.uniformOfFintype X).map fun x => (x, s) := by
  simp [Eff.uniform, runE, PMF.map]
  rfl

/-- **Compiled code, run against a resource, is the code run against it.** -/
theorem kernel_run_toProg {α : Type} {B : KlPMF} (c : Eff I α)
    (k : α → Prog I.iface (𝟙_ KlPMF) B) (s : R.State) :
    kernel (run R (c.toProg (Γ := []) k)) ((PUnit.unit, s) : (_ ⊗ _ : KlPMF)) =
      (runE R c s).bind fun p => kernel (run R (k p.1)) ((PUnit.unit, p.2) : (_ ⊗ _ : KlPMF)) := by
  induction c generalizing s with
  | pure a =>
    show kernel (run R (k a)) _ = (PMF.pure (a, s)).bind _
    rw [PMF.pure_bind]
  | draw X c ih =>
    simp only [Eff.toProg, sampleAt, runE]
    simp [run_precomp, intro, split, join, appendIso, PMF.bind_bind, PMF.pure_bind, ih]
    rfl
  | ask i q c ih =>
    simp only [Eff.toProg, runE]
    simp [run_precomp, intro, split, join, appendIso, PMF.bind_bind, PMF.pure_bind, ih]

/-- Reading the registers of the state, run against a resource: the branch for the values held. -/
theorem kernel_run_readVals {B : KlPMF} :
    (Ts : List (RegTy KlPMF)) → (k : Vals Ts → Prog I.iface (𝟙_ KlPMF) B) → (v : Vals Ts) →
    (s : R.State) →
      kernel (run R (readVals Ts k)) ((ev Ts v, s) : (_ ⊗ _ : KlPMF)) =
        kernel (run R (k v)) ((PUnit.unit, s) : (_ ⊗ _ : KlPMF))
  | [], k, ⟨⟩, s => rfl
  | T :: Ts, k, (x, vs), s => by
    simp only [readVals, run, run_precomp, register_case, kernel_caseK, ev_cons]
    simp [PMF.pure_bind, kernel_run_readVals Ts]

/-- **A classical converter's answer, run against a resource**: its code, run against it, on the
question and the state's values. -/
theorem kernel_run_answer {O : CIface KlPMF} {Ts : List (RegTy KlPMF)} (h : CIface.Handler I O Ts)
    (j : O.Port) (q : O.Q j) (v : Vals Ts) (s : R.State) :
    kernel (run R (h.answer j)) ((((q, ev Ts v) : (_ ⊗ _ : KlPMF)), s) : (_ ⊗ _ : KlPMF)) =
      (runE R (h j q v) s).bind fun p =>
        PMF.pure ((((p.1.1, ev Ts p.1.2) : (_ ⊗ _ : KlPMF)), p.2) : (_ ⊗ _ : KlPMF)) := by
  have := kernel_run_readVals R (RegTy.of (O.Q j) :: Ts)
    (fun qv => (h j qv.1 qv.2).toProg (Γ := []) fun av =>
      .ret (writeVals (RegTy.of (O.A j) :: Ts) av)) (q, v) s
  simp only [CIface.Handler.answer] at this ⊢
  rw [ev_cons] at this
  rw [this, kernel_run_toProg]
  simp

/-- A state of registers, as the values it holds (`ev`'s inverse). -/
def unev : (Ts : List (RegTy KlPMF)) → (ctx (regs Ts) : KlPMF) → Vals Ts
  | [], _ => PUnit.unit
  | _ :: Ts, p => (p.1, unev Ts p.2)

theorem ev_unev : (Ts : List (RegTy KlPMF)) → (w : (ctx (regs Ts) : KlPMF)) → ev Ts (unev Ts w) = w
  | [], ⟨⟩ => rfl
  | _ :: Ts, (x, w) => by simp [unev, ev_unev Ts w]

/-- **A classical converter's answer, run against a resource**, as a kernel. -/
theorem run_answer {O : CIface KlPMF} {Ts : List (RegTy KlPMF)} (h : CIface.Handler I O Ts)
    (j : O.Port) : run R (h.answer j) = ofKernel fun (x : ((O.iface.In j ⊗ ctx (regs Ts)) ⊗ R.State : KlPMF)) =>
      (runE R (h j x.1.1 (unev Ts x.1.2)) x.2).bind fun p =>
        PMF.pure ((((p.1.1, ev Ts p.1.2) : (_ ⊗ _ : KlPMF)), p.2) : (_ ⊗ _ : KlPMF)) := by
  refine hom_ext fun ⟨⟨q, w⟩, s⟩ => ?_
  conv_lhs => rw [← ev_unev Ts w]
  exact kernel_run_answer R h j q (unev Ts w) s

/-- **A classical resource's step**, as a kernel. -/
theorem res_step {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts)
    (j : O.Port) : (CIface.Handler.res init h).step j =
      ofKernel fun (x : (O.iface.In j ⊗ ctx (regs Ts) : KlPMF)) =>
        (toPMF (h j x.1 (unev Ts x.2))).bind fun p => PMF.pure ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) := by
  refine hom_ext fun ⟨q, w⟩ => ?_
  conv_lhs => rw [← ev_unev Ts w]
  exact kernel_res_step init h j q (unev Ts w)

/-- **A classical resource's preparation**, as a kernel. -/
theorem res_init {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    (CIface.Handler.res init h).init = ofKernel fun _ => (toPMF init).map (ev Ts) :=
  hom_ext fun _ => kernel_res_init init h

/-- The empty classical interface has no ports (found directly: the search through `CIface` times
out). -/
instance : IsEmpty (CIface.empty (C := KlPMF)).iface.Port := ⟨fun e => PEmpty.elim e⟩

/-- **A classical converter's preparation**, as a kernel. -/
theorem close_init {Ts : List (RegTy KlPMF)} (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) :
    (init.toProg (Γ := []) fun v => Prog.ret (writeVals Ts v)).close =
      ofKernel fun _ => (toPMF init).map (ev Ts) :=
  hom_ext fun u => by cases u; rw [kernel_toProg]; simp [PMF.map, Function.comp_def]

/-- A generated relay's port map is the identity on ports. -/
theorem sumRelabel_f (I J : CIface KlPMF) (j) : (I.sumRelabel J).f j = j := rfl

/-- A relay's `eqToHom`, between objects equal but not syntactically, as a `det` of a `cast`: once
collapsed, `rfl` sees through it. -/
theorem eqToHom_det {X Y : KlPMF} (h : X = Y) :
    eqToHom h = det fun x : X => (cast (congrArg KlPMF.carrier h) x : Y) := by
  subst h; rfl

/-- `CIface.Handler.res`, reducible: ac-lang's is a plain `def`, so its `State` does not reduce at
`simp`'s transparency, and lemmas about morphisms typed through it fail to match. -/
@[reducible] def resR {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    Resource O.iface where
  State := ctx (regs Ts)
  init := (init.toProg (Γ := []) fun v => .ret (writeVals Ts v)).close
  step j := (h.answer j).close

theorem res_eq {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    CIface.Handler.res init h = resR init h := rfl

/-- **A classical resource's answer**, as a kernel. -/
theorem close_answer {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (h : CIface.Handler CIface.empty O Ts) (j : O.Port) : (h.answer j).close =
      ofKernel fun (x : (O.iface.In j ⊗ ctx (regs Ts) : KlPMF)) =>
        (toPMF (h j x.1 (unev Ts x.2))).bind fun p => PMF.pure ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) := by
  refine hom_ext fun ⟨q, w⟩ => ?_
  conv_lhs => rw [← ev_unev Ts w]
  have := kernel_readVals (RegTy.of (O.Q j) :: Ts)
    (fun qv => (h j qv.1 qv.2).toProg (Γ := []) fun av =>
      .ret (writeVals (RegTy.of (O.A j) :: Ts) av)) (q, unev Ts w)
  simp only [CIface.Handler.answer] at this ⊢
  rw [ev_cons] at this
  rw [this, kernel_toProg]
  simp

end ACOtp.LangRun

namespace ACOtp.Lang

model ACClassical.KlPMF

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

resource KEY (K : Type) where
  -- A uniform key, drawn when the resource is prepared; Alice and Bob read it.
  interface A : Read => Value K
  interface B : Read => Value K
  state k : K <-$ uniform K
  rule read (i in {A, B}): on i.Read do reply i.Value k

resource AUT (M : Type) where
  -- A one-shot authenticated channel: Eve sees the message and says when to deliver it.
  interface A : Send M => Sent
  interface B : Recv => Got (Option M)
  interface E
    Tap     => Seen (Option M)
    Deliver => Done
  state msg      : Option M := none
  state released : Bool     := false
  rule send:    on A.Send m do msg := msg.or (some m)
                               reply A.Sent
  rule recv:    on B.Recv do reply B.Got (if released then msg else none)
  rule tap:     on E.Tap do reply E.Seen msg
  rule deliver: on E.Deliver do released := released || msg.isSome
                                reply E.Done

resource SEC (M : Type) where
  -- A one-shot secure channel: Eve sees only whether something was sent.
  interface A : Send M => Sent
  interface B : Recv => Got (Option M)
  interface E
    Tap     => Seen Bool
    Deliver => Done
  state msg      : Option M := none
  state released : Bool     := false
  rule send:    on A.Send m do msg := msg.or (some m)
                               reply A.Sent
  rule recv:    on B.Recv do reply B.Got (if released then msg else none)
  rule tap:     on E.Tap do reply E.Seen msg.isSome
  rule deliver: on E.Deliver do released := released || msg.isSome
                                reply E.Done

protocol otp where
  assumes key  : KEY G
  assumes chan : AUT G
  builds  sec  : SEC G

  converter enc at A :=
    on out.Send m =>
      k <- key.Read
      chan.Send (m + k)
      reply out.Sent

  converter dec at B :=
    on out.Recv =>
      x <- chan.Recv
      k <- key.Read
      reply out.Got (x.map (· - k))

-- `KEY` has no ports for Eve, yet a claim assuming it needs a blocker. Unlike the other commands,
-- `blocking` does not read off what its resource needs (`KEY K` draws, so `Fintype K`,
-- `Nonempty K`): they are written by hand.
blocking quiet (K : Type) [Fintype K] [Nonempty K] for E of KEY K := skip

-- Nobody attacking: a flush delivers.
blocking deliverA (M : Type) for E of AUT M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

blocking deliverS (M : Type) for E of SEC M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

claim otp_secure : [ key : KEY G, chan : AUT G ] -[ otp, 0 ]-> sec : SEC G
where
  simulator sim :=
    state c : Option G := none
    on out.chan.Tap =>
      sent <- sec.Tap
      when not sent: reply out.chan.Seen none
      when c is none: c <-$ uniform G
      reply out.chan.Seen (some (c value))
    on out.chan.Deliver =>
      sec.Deliver
      reply out.chan.Done


/-- The generated claim is a construction of the core, shaped as `otp_constructs`. -/
example : ∃ m, otp_secure.statement G = AC.Constructs ((KEY G).pair (AUT G)) (otp G) (SEC G)
    (((quiet G).par (deliverA G)).comp (otp_secure.zeta G)) (deliverS G)
    ((otp_secure.sim G).comp (AC.Converter.relay m)) (fun _ => 0) (fun _ => 0) := ⟨_, rfl⟩

/-! ## Toward a proof: the generated ideal world

The first step of the security proof, on the generated systems: the flat ideal world (as in
`Secure.lean`, on the generated faces) simulates the generated ideal world. It goes through, but
costs 114k heartbeats against 7.3k for the hand-written one (`idealF_ideal`): see `AGENTS.md`, L4. -/

section ideal
open CategoryTheory MonoidalCategory AC ACClassical KlPMF ACOtp ACOtp.LangRun

/-- The generated ideal world, as a stack of `attach`es. -/
abbrev idealGR := attach (AC.Converter.parR (SEC.H G).iface ((otp_secure.sim G).comp
  (AC.Converter.relay ⟨id, fun _ => rfl, fun _ => rfl⟩)))
    (attach (AC.Converter.relay ((SEC.H G).sumRelabel (SEC.E G))) (resR (SEC.init G) (SEC.handler G)))

/-- What Eve sees on a tap of the flat ideal world. -/
def tapG (p : PUnit × (Option (G × Option G) × Bool)) :
    PMF (Option G × (Option (G × Option G) × Bool)) :=
  match p.2.1 with
  | none => PMF.pure (none, p.2)
  | some (_, some c) => PMF.pure (some c, p.2)
  | some (m, none) => (PMF.uniformOfFintype G).map fun c => (some c, (some (m, some c), p.2.2))

/-- The flat ideal world, on the generated faces. -/
abbrev idealFG : Resource ((SEC.H G).iface ⊕ᵢ ((KEY.E G).sum (AUT.E G)).iface) where
  State := .of (Option (G × Option G) × Bool)
  init := det fun _ => (none, false)
  step
    | .inl (.inl .Send) => det fun (p : G × (Option (G × Option G) × Bool)) =>
        (PUnit.unit, (p.2.1.or (some (p.1, none)), p.2.2))
    | .inl (.inr .Recv) => det fun (p : PUnit × (Option (G × Option G) × Bool)) =>
        ((if p.2.2 then p.2.1 else none).map Prod.fst, p.2)
    | .inr (.inr .Tap) => ofKernel (tapG G)
    | .inr (.inr .Deliver) => det fun (p : PUnit × (Option (G × Option G) × Bool)) =>
        (PUnit.unit, (p.2.1, p.2.2 || p.2.1.isSome))

unseal SEC.res SEC.handler otp_secure.sim otp_secure.sim.handler otp_secure.sim.init SEC.init in
def idealFG_idealG : Resource.Hom (idealFG G) (idealGR G) where
  h := det fun s => ((PUnit.unit, (s.1.bind Prod.snd, PUnit.unit)),
    (PUnit.unit, (s.1.map Prod.fst, (s.2, PUnit.unit))))
  init := by
    ac_norm [close_init, otp_secure.sim]
    rw [close_init, close_init]
    det_norm
    refine hom_ext fun u => ?_
    simp [SEC.init, otp_secure.sim.init, Function.comp_def, PMF.pure_map, PMF.pure_bind]
  step := by
    rintro ((⟨⟩ | ⟨⟩) | (e | (⟨⟩ | ⟨⟩)))
    case inr.inl => exact nomatch e
    all_goals ac_norm [run_answer, close_answer, otp_secure.sim]
    all_goals try dsimp (config := { proj := false }) only [sumRelabel_f]
    all_goals simp only [otp_secure.sim.handler, SEC.handler, unev, ev, id, Eff.query, Eff.uniform,
      runE_bind, runE, runE_pure]
    all_goals ac_norm [close_answer]
    all_goals try dsimp (config := { proj := false }) only [sumRelabel_f]
    all_goals try simp only [eqToHom_det]
    all_goals ac_norm [toPMF_pure']
    all_goals refine hom_ext fun ⟨x, s, r⟩ => ?_
    all_goals rcases s with _ | ⟨m, _ | c⟩ <;> cases r
    all_goals simp [tapG, PMF.pure_bind, PMF.map_comp, PMF.pure_map, Function.comp_def]
    all_goals try (erw [PMF.pure_map, PMF.pure_map]; rfl)
    all_goals simp [SEC.handler, unev, ev, runE, runE_bind, runE_map, PMF.pure_bind, PMF.map_comp,
      PMF.bind_bind, PMF.pure_map, Function.comp_def]
    all_goals (repeat (first | (erw [PMF.pure_map]) | (erw [PMF.pure_bind])))
    all_goals simp [runE, runE_bind, runE_map, PMF.pure_bind, PMF.map_comp, PMF.bind_bind,
      PMF.pure_map, Function.comp_def]
    all_goals erw [cast_eq]
    all_goals simp [runE, runE_map, PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
end ideal

end ACOtp.Lang
