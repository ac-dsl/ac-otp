/-
# The one-time pad in ac-lang

The same claim as `Secure.lean`, written in the language; the only file of this repo that imports
`ACLang`. The specification is 90 lines against `Defs.lean`'s 230, and it elaborates as written:
`KEY`, which Eve cannot reach, is blocked by the generated `KEY.skip`.

**Its statement is not phase 3's.** `otp_secure.statement` has the same shape as `otp_constructs`
(checked below by `rfl`): `[KEY, AUT]` paired by the core's `pair`, the protocol, `SEC`, the blockers
side by side, the simulator behind a relay, errors `0`. But its systems are the generated ones: faces
are `CIface`s with inductive ports (`SEC.A.Tag.Send`), each resource is its handler's resource
behind a relay (`N.res.toConv.comp (relay (sumRelabel …))`), each party a compiled handler. So it is
neither `rfl` nor `of_equiv` to phase 3, and relating the two, or proving it directly, means
computing a generated world's steps, with ac-classical's reading of classical code run against a
resource (`ACClassical.Run`). It is proved below, `otp_secure_holds`, with the standard axioms.
-/
import ACLang
import ACClassical.Run
import ACOtp.Run

open AcSpec ACLang ACClassical.KlPMF

noncomputable section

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
    (((KEY.skip G).par (deliverA G)).comp (otp_secure.zeta G)) (deliverS G)
    ((otp_secure.sim G).comp (AC.Converter.relay m)) (fun _ => 0) (fun _ => 0) := ⟨_, rfl⟩

/-! ## The proof, from the generated systems

Each generated component is equivalent to a flat one on the same faces, written as `Defs.lean`
writes the hand components: resources by a simulation (`KEY_equiv`, …), parties and the simulator
by a simulation of converters, against every resource (`enc_equiv`, …), each computing one
component's steps only. The worlds, made of flat components, are then related as in `Secure.lean`:
the coupling (`idealF_realFG`), and bookkeeping (`realFG_realF`). Availability comes from security
(`simBlockG`, ac-core's `Secure.available_of_equiv`).

Generated ports are inductive tags, which `rintro ⟨⟩` does not split: they are split by `cases`. -/

section proof
open CategoryTheory MonoidalCategory AC ACClassical KlPMF ACOtp

theorem Relabel.mk_f' {P Q : Interface KlPMF} (f : Q.Port → P.Port) (hIn hOut) :
    (Relabel.mk (P := P) (Q := Q) f hIn hOut).f = f := rfl

/-- `KEY`, flat, on its generated faces. -/
@[reducible] def KEYf : Converter Interface.empty ((KEY.H G).iface ⊕ᵢ (KEY.E G).iface) := Resource.toConv
  { State := .of G
    init := unifK G
    step
      | .inl (.inl .Read) | .inl (.inr .Read) => det fun (p : PUnit × G) => (p.2, p.2)
      | .inr e => nomatch e }

omit [AddCommGroup G] in
unseal_spec KEY in
theorem KEY_equiv : KEYf G ≈ KEY G := by
  refine equiv_of_hom rfl rfl
    { h := det fun k => (PUnit.unit, (k, PUnit.unit))
      init := ?_
      step := ?_ }
  · ac_norm [KEY, KEY.res]
    rw [close_init]
    det_norm
    exact ofKernel_ext fun _ => by simp [KEY.init, Function.comp_def, PMF.map]
  · rintro ((⟨⟩ | ⟨⟩) | e)
    case refine_2.inr => cases e
    all_goals ac_norm [KEY, KEY.res, close_answer]
    all_goals refine hom_ext fun ⟨x, k⟩ => ?_
    all_goals simp [KEY.handler, unev, Function.comp_def, PMF.pure_bind, PMF.pure_map]

/-- `enc`, flat. -/
@[reducible] def encf : Converter ((KEY.A G).sum (AUT.A G)).iface (SEC.A G).iface where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ :=
    .call (.inl .Read) (.of G) (det fun (p : G × PUnit) => (p.1, PUnit.unit))
      (.call (.inr .Send) (𝟙_ KlPMF) (det fun (p : G × G) => (PUnit.unit, p.1 + p.2))
        (.ret (det fun _ => (PUnit.unit, PUnit.unit))))

unseal_spec otp in
theorem enc_equiv : encf G ≈ otp.enc G := by
  refine Converter.Hom.equiv
    { h := 𝟙 _
      init := ?_
      answer := ?_ }
  · ac_norm [otp.enc]
    rw [close_init]
    refine hom_ext fun u => ?_
    simp [otp.enc.init, PMF.pure_map]
    rfl
  · intro R j
    cases j
    ac_norm [otp.enc, run_answer]
    refine hom_ext fun ⟨⟨m, u⟩, s⟩ => ?_
    simp [otp.enc.handler, Eff.query, runE_ask, Function.comp_def, PMF.pure_bind, PMF.bind_bind]
    rfl
/-- `AUT`, flat. -/
@[reducible] def AUTf : Converter Interface.empty ((AUT.H G).iface ⊕ᵢ (AUT.E G).iface) := Resource.toConv
  { State := .of (Option G × Bool)
    init := det fun _ => (none, false)
    step
      | .inl (.inl .Send) => det fun (p : G × (Option G × Bool)) => (PUnit.unit, (p.2.1.or (some p.1), p.2.2))
      | .inl (.inr .Recv) => det fun (p : PUnit × (Option G × Bool)) => (if p.2.2 then p.2.1 else none, p.2)
      | .inr .Tap => det fun (p : PUnit × (Option G × Bool)) => (p.2.1, p.2)
      | .inr .Deliver => det fun (p : PUnit × (Option G × Bool)) =>
          (PUnit.unit, (p.2.1, p.2.2 || p.2.1.isSome)) }

omit [AddCommGroup G] [Fintype G] [Nonempty G] in
unseal_spec AUT in
theorem AUT_equiv : AUTf G ≈ AUT G := by
  refine equiv_of_hom rfl rfl
    { h := det fun s => (PUnit.unit, (s.1, (s.2, PUnit.unit)))
      init := ?_
      step := ?_ }
  · ac_norm [AUT, AUT.res]
    rw [close_init]
    det_norm
    exact ofKernel_ext fun _ => by simp [AUT.init, Function.comp_def, PMF.map]
  · rintro ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩))
    all_goals ac_norm [AUT, AUT.res, close_answer]
    all_goals refine hom_ext fun ⟨x, s⟩ => ?_
    all_goals simp [AUT.handler, unev, Function.comp_def, PMF.pure_bind, PMF.pure_map]

/-- `SEC`, flat. -/
@[reducible] def SECf : Converter Interface.empty ((SEC.H G).iface ⊕ᵢ (SEC.E G).iface) := Resource.toConv
  { State := .of (Option G × Bool)
    init := det fun _ => (none, false)
    step
      | .inl (.inl .Send) => det fun (p : G × (Option G × Bool)) => (PUnit.unit, (p.2.1.or (some p.1), p.2.2))
      | .inl (.inr .Recv) => det fun (p : PUnit × (Option G × Bool)) => (if p.2.2 then p.2.1 else none, p.2)
      | .inr .Tap => det fun (p : PUnit × (Option G × Bool)) => (p.2.1.isSome, p.2)
      | .inr .Deliver => det fun (p : PUnit × (Option G × Bool)) =>
          (PUnit.unit, (p.2.1, p.2.2 || p.2.1.isSome)) }

omit [AddCommGroup G] [Fintype G] [Nonempty G] in
unseal_spec SEC in
theorem SEC_equiv : SECf G ≈ SEC G := by
  refine equiv_of_hom rfl rfl
    { h := det fun s => (PUnit.unit, (s.1, (s.2, PUnit.unit)))
      init := ?_
      step := ?_ }
  · ac_norm [SEC, SEC.res]
    rw [close_init]
    det_norm
    exact ofKernel_ext fun _ => by simp [SEC.init, Function.comp_def, PMF.map]
  · rintro ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩))
    all_goals ac_norm [SEC, SEC.res, close_answer]
    all_goals refine hom_ext fun ⟨x, s⟩ => ?_
    all_goals simp [SEC.handler, unev, Function.comp_def, PMF.pure_bind, PMF.pure_map]

/-- `dec`, flat. -/
@[reducible] def decf : Converter ((KEY.B G).sum (AUT.B G)).iface (SEC.B G).iface where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ :=
    .call (.inr .Recv) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
      (.call (.inl .Read) (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
        (.ret (det fun (p : Option G × G) => (p.1.map (· - p.2), PUnit.unit))))

unseal_spec otp in
theorem dec_equiv : decf G ≈ otp.dec G := by
  refine Converter.Hom.equiv
    { h := 𝟙 _
      init := ?_
      answer := ?_ }
  · ac_norm [otp.dec]
    rw [close_init]
    refine hom_ext fun u => ?_
    simp [otp.dec.init, PMF.pure_map]
    rfl
  · intro R j
    cases j
    ac_norm [otp.dec, run_answer]
    refine hom_ext fun ⟨⟨u, w⟩, s⟩ => ?_
    simp [otp.dec.handler, Eff.query, runE_ask, Function.comp_def, PMF.pure_bind, PMF.bind_bind]
    rfl

/-- The simulator behind its relay, flat: the statement's simulator. -/
@[reducible] def simf : Converter (SEC.E G).iface ((KEY.E G).iface ⊕ᵢ (AUT.E G).iface) where
  State := .of (Option G)
  init := det fun _ => none
  answer
    | .inl e => nomatch e
    | .inr .Tap =>
        .call .Tap (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
          (.ret <| ofKernel fun (p : Option G × Bool) =>
            if p.2 then
              match p.1 with
              | some c => PMF.pure (some c, some c)
              | none => (PMF.uniformOfFintype G).map fun c => (some c, some c)
            else PMF.pure (none, p.1))
    | .inr .Deliver =>
        .call .Deliver (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
          (.ret (det fun (p : Option G × PUnit) => (PUnit.unit, p.1)))

omit [AddCommGroup G] in
unseal_spec otp_secure in
theorem sim_equiv : simf G ≈ (otp_secure.sim G).comp (AC.Converter.relay
    (⟨id, by ports_rfl, by ports_rfl⟩ : AC.Relabel ((KEY.E G).sum (AUT.E G)).iface ((KEY.E G).iface ⊕ᵢ (AUT.E G).iface))) := by
  refine Converter.Hom.equiv
    { h := det fun c => (PUnit.unit, (c, PUnit.unit))
      init := ?_
      answer := ?_ }
  · ac_norm [otp_secure.sim]
    rw [close_init]
    refine hom_ext fun u => ?_
    simp [otp_secure.sim.init, PMF.pure_map, Function.comp_def, PMF.pure_bind]
  · intro R j
    rcases j with e | ⟨⟩ | ⟨⟩
    case inl => cases e
    all_goals ac_norm [otp_secure.sim, run_answer, Relabel.mk_f']
    all_goals refine hom_ext fun ⟨⟨u, c⟩, s⟩ => ?_
    all_goals simp [otp_secure.sim.handler, unev, Eff.query, runE_ask, Function.comp_def, PMF.pure_bind,
      PMF.bind_bind]
    all_goals simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    all_goals congr 1
    all_goals funext ⟨b, t⟩
    all_goals cases b <;> cases c <;> simp [runE, Eff.uniform, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
/-- `otp`, its parties flat. -/
@[reducible] def otpf : AC.Converter ((KEY.H G).iface ⊕ᵢ (AUT.H G).iface) (SEC.H G).iface :=
  AC.Converter.comp
    (AC.Converter.relay
      ({ f := fun
            | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
            | Sum.inl (Sum.inr x) => Sum.inr (Sum.inl x)
            | Sum.inr (Sum.inl x) => Sum.inl (Sum.inr x)
            | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x),
          hIn := by ports_rfl, hOut := by ports_rfl } :
        AC.Relabel ((KEY.H G).iface ⊕ᵢ (AUT.H G).iface)
          (((KEY.A G).sum (AUT.A G)).iface ⊕ᵢ ((KEY.B G).sum (AUT.B G)).iface)))
    (AC.Converter.comp (AC.Converter.par (encf G) (decf G))
      (AC.Converter.relay ({ f := id, hIn := by ports_rfl, hOut := by ports_rfl } :
          AC.Relabel ((SEC.A G).iface ⊕ᵢ (SEC.B G).iface) (SEC.H G).iface)))

unseal_spec otp in
theorem otp_equiv : otpf G ≈ otp G :=
  Converter.q_eq_q.1 (by
    simp only [otp, otpf, Converter.q_comp, Converter.q_parL, Converter.q_parR,
      Converter.q_eq_q.2 (enc_equiv G),
      Converter.q_eq_q.2 (dec_equiv G)])

abbrev ER := (KEY.E G).iface ⊕ᵢ (AUT.E G).iface
abbrev realF' := ((KEYf G).pair (AUTf G)).comp ((otpf G).parL (ER G))
abbrev idealF' := (SECf G).comp (Converter.parR (SEC.H G).iface (simf G))

theorem encf_answer (j) : (encf G).answer j =
    .call (.inl .Read) (.of G) (det fun (p : G × PUnit) => (p.1, PUnit.unit))
      (.call (.inr .Send) (𝟙_ KlPMF) (det fun (p : G × G) => (PUnit.unit, p.1 + p.2))
        (.ret (det fun _ => (PUnit.unit, PUnit.unit)))) := rfl

theorem decf_answer (j) : (decf G).answer j =
    .call (.inr .Recv) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
      (.call (.inl .Read) (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
        (.ret (det fun (p : Option G × G) => (p.1.map (· - p.2), PUnit.unit)))) := rfl

omit [AddCommGroup G] in
theorem simf_tap : (simf G).answer (.inr .Tap) =
    .call .Tap (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
      (.ret <| ofKernel fun (p : Option G × Bool) =>
        if p.2 then
          match p.1 with
          | some c => PMF.pure (some c, some c)
          | none => (PMF.uniformOfFintype G).map fun c => (some c, some c)
        else PMF.pure (none, p.1)) := rfl

omit [AddCommGroup G] in
theorem simf_deliver : (simf G).answer (.inr .Deliver) =
    .call .Deliver (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
      (.ret (det fun (p : Option G × PUnit) => (PUnit.unit, p.1))) := rfl

/-- The real world, flat: the key, the ciphertext if sent, and whether it was delivered. -/
abbrev realFG : Resource ((SEC.H G).iface ⊕ᵢ ER G) where
  State := .of (G × Option G × Bool)
  init := ofKernel fun _ => (PMF.uniformOfFintype G).map fun k => (k, none, false)
  step
    | .inl (.inl .Send) => det fun (p : G × (G × Option G × Bool)) =>
        (PUnit.unit, (p.2.1, p.2.2.1.or (some (p.1 + p.2.1)), p.2.2.2))
    | .inl (.inr .Recv) => det fun (p : PUnit × (G × Option G × Bool)) =>
        ((if p.2.2.2 then p.2.2.1 else none).map (· - p.2.1), p.2)
    | .inr (.inl e) => nomatch e
    | .inr (.inr .Tap) => det fun (p : PUnit × (G × Option G × Bool)) => (p.2.2.1, p.2)
    | .inr (.inr .Deliver) => det fun (p : PUnit × (G × Option G × Bool)) =>
        (PUnit.unit, (p.2.1, p.2.2.1, p.2.2.2 || p.2.2.1.isSome))

/-- Bookkeeping: the flat real world is the real world of flat components. -/
def realFG_realF : Resource.Hom (realFG G) (realF' G).toRes where
  h := det fun s => (((PUnit.unit, PUnit.unit, PUnit.unit), PUnit.unit),
    (PUnit.unit, (s.2.1, s.2.2), s.1, PUnit.unit))
  init := by
    refine hom_ext fun u => ?_
    simp [PMF.map, PMF.bind_bind, PMF.pure_bind]
  step := by
    rintro ((a | a) | (e | a))
    case inr.inl => cases e
    all_goals cases a
    all_goals ac_norm [encf_answer, decf_answer, Relabel.mk_f', id_eq]
    all_goals rfl

/-- The coupling, from the flat ideal world's state (the simulator's `c`, `SEC`'s message,
delivered or not), as in `Secure.lean`. -/
def coupleG (s : Option G × (Option G × Bool)) : PMF (G × Option G × Bool) :=
  match s.2.1, s.1 with
  | none, _ => (PMF.uniformOfFintype G).map fun k => (k, none, s.2.2)
  | some m, none => (PMF.uniformOfFintype G).map fun k => (k, some (m + k), s.2.2)
  | some m, some c => PMF.pure (c - m, some c, s.2.2)

/-- **The one-time pad**, on the generated faces. -/
def idealF_realFG : Resource.HomOn (idealF' G).toRes (realFG G) where
  I := det fun s => (if s.2.1.isSome then s.1 else none, s.2)
  h := ofKernel (coupleG G)
  init_I := by det_norm; rfl
  init := by det_norm; exact ofKernel_ext fun _ => rfl
  step_I := by
    rintro ((a | a) | (e | a))
    case inr.inl => cases e
    all_goals cases a
    all_goals ac_norm [simf_tap, simf_deliver]
    all_goals first
      | (refine det_ext fun ⟨x, c, s, r⟩ => ?_; rcases s with _ | m <;> rfl)
      | (refine ofKernel_ext fun ⟨x, c, s, r⟩ => ?_
         rcases c with _ | c <;> rcases s with _ | m <;>
           simp [PMF.map_comp, PMF.pure_map, Function.comp_def])
  step := by
    rintro ((a | a) | (e | a))
    case inr.inl => cases e
    all_goals cases a
    all_goals ac_norm [simf_tap, simf_deliver]
    all_goals refine ofKernel_ext fun ⟨x, c, s, r⟩ => ?_
    all_goals rcases s with _ | m <;> simp [coupleG, PMF.map_comp, Function.comp_def]
    all_goals rcases c with _ | c <;> simp [PMF.map_comp, PMF.pure_map, Function.comp_def]
    all_goals simp only [PMF.map, Function.comp_def]
    all_goals rw [← bind_uniform_equiv (Equiv.addLeft m)]
    all_goals simp
/-- The statement's simulator. -/
abbrev σG := (otp_secure.sim G).comp (AC.Converter.relay
    (⟨id, by ports_rfl, by ports_rfl⟩ : AC.Relabel ((KEY.E G).sum (AUT.E G)).iface ((KEY.E G).iface ⊕ᵢ (AUT.E G).iface)))

/-- **The generated worlds are equal**: each component by its flat reading, then the pad. -/
theorem ideal_equiv_real : (SEC G).comp (Converter.parR (SEC.H G).iface (σG G)) ≈
    ((KEY G).pair (AUT G)).comp ((otp G).parL (ER G)) := by
  have hI : (SEC G).comp (Converter.parR (SEC.H G).iface (σG G)) ≈ idealF' G :=
    Converter.q_eq_q.1 (by
      simp only [Converter.q_comp, Converter.q_parR, ← Converter.q_eq_q.2 (SEC_equiv G),
        ← Converter.q_eq_q.2 (sim_equiv G)])
  have hR : realF' G ≈ ((KEY G).pair (AUT G)).comp ((otp G).parL (ER G)) :=
    Converter.q_eq_q.1 (by
      simp only [Converter.q_comp, Converter.q_parL, Converter.q_eq_q.2 (KEY_equiv G),
        Converter.q_eq_q.2 (otp_equiv G)]
      rw [Converter.q_parR, Converter.q_parR, Converter.q_eq_q.2 (AUT_equiv G)])
  exact hI.trans (((equiv_of_homOn (W' := (realFG G).toConv) rfl rfl (idealF_realFG G)).trans
    (equiv_of_hom (W := (realFG G).toConv) rfl rfl (realFG_realF G))).trans hR)

/-- **The pad is perfectly secure**, as the language states it. -/
theorem otp_secure_sec : AC.Secure Set.univ ((KEY G).pair (AUT G)) (otp G) (SEC G) (σG G) (fun _ => 0) :=
  fun D _ => by rw [AC.dist, resource_equiv_iff.1 (ideal_equiv_real G) D, sub_self, abs_zero]

unseal_spec KEY deliverA deliverS otp_secure in
/-- **The simulator commutes with blocking**: a flush delivers either way. -/
def simBlockG : Converter.Hom ((simf G).comp (((KEY.skip G).par (deliverA G)).comp (otp_secure.zeta G)))
    (deliverS G) where
  h := det fun _ => PUnit.unit
  init := by
    ac_norm [KEY.skip, deliverA, deliverS, otp_secure.zeta, otp_secure.adapter]
    rw [close_init, close_init, close_init, close_init]
    refine hom_ext fun u => ?_
    simp [Function.comp_def, PMF.pure_bind, deliverS.init, PMF.pure_map]
  answer R j := by
    cases j
    ac_norm [KEY.skip, deliverA, deliverS, otp_secure.zeta, otp_secure.adapter, run_answer, simf_deliver,
      Relabel.mk_f', id_eq]
    refine hom_ext fun ⟨⟨u, w⟩, s⟩ => ?_
    simp only [kernel_comp, kernel_ofKernel, Function.comp_def, Eff.query, runE_ask, runE_map,
      deliverS.handler, bind_pure_comp]
    ac_norm [KEY.skip, deliverA, run_answer, close_answer, simf_deliver, Relabel.mk_f', id_eq]
    simp only [kernel_det, kernel_ofKernel, Function.comp_def, PMF.pure_bind, PMF.map_bind, PMF.bind_bind,
      deliverA.handler, Eff.query, runE_ask, runE_map, bind_pure_comp, runE_pure_ctor]
    ac_norm [simf_deliver]
    simp [kernel_comp, kernel_det, kernel_whiskerLeft, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

/-- **The claim of the language, proved**: from the generated systems, at error `0`. -/
theorem otp_secure_holds : otp_secure.statement G :=
  AC.Secure.available_of_equiv (otp_secure_sec G)
    ((Converter.Equiv.comp_left (Converter.Equiv.symm (sim_equiv G)) _).trans (simBlockG G).equiv)

end proof

end ACOtp.Lang
