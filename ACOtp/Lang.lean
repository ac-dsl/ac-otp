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
resource (`ACClassical.Run`).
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

/-! ## Toward a proof: the generated ideal world

The first step of the security proof, on the generated systems: the flat ideal world (as in
`Secure.lean`, on the generated faces) simulates the generated ideal world. -/

section ideal
open CategoryTheory MonoidalCategory AC ACClassical KlPMF ACOtp

/-- The flat ideal world, on the generated faces. -/
abbrev idealFG : Resource ((SEC.H G).iface ⊕ᵢ ((KEY.E G).sum (AUT.E G)).iface) where
  State := .of (Option (G × Option G) × Bool)
  init := det fun _ => (none, false)
  step
    | .inl (.inl .Send) => det fun (p : G × (Option (G × Option G) × Bool)) =>
        (PUnit.unit, (p.2.1.or (some (p.1, none)), p.2.2))
    | .inl (.inr .Recv) => det fun (p : PUnit × (Option (G × Option G) × Bool)) =>
        ((if p.2.2 then p.2.1 else none).map Prod.fst, p.2)
    | .inr (.inr .Tap) => ofKernel fun p => match p.2.1 with
        | none => PMF.pure (none, p.2)
        | some (_, some c) => PMF.pure (some c, p.2)
        | some (m, none) => (PMF.uniformOfFintype G).map fun c => (some c, (some (m, some c), p.2.2))
    | .inr (.inr .Deliver) => det fun (p : PUnit × (Option (G × Option G) × Bool)) =>
        (PUnit.unit, (p.2.1, p.2.2 || p.2.1.isSome))

unseal_spec SEC otp_secure in
def idealFG_idealG : Resource.Hom (idealFG G) ((SEC G).comp (Converter.parR (SEC.H G).iface
    ((otp_secure.sim G).comp (AC.Converter.relay ⟨id, fun _ => rfl, fun _ => rfl⟩)))).toRes where
  h := det fun s => ((PUnit.unit, (s.1.bind Prod.snd, PUnit.unit)),
    (PUnit.unit, (s.1.map Prod.fst, (s.2, PUnit.unit))))
  init := by
    ac_norm [SEC, SEC.res, otp_secure.sim]
    rw [close_init, close_init]
    det_norm
    refine hom_ext fun u => ?_
    simp [SEC.init, otp_secure.sim.init, Function.comp_def, PMF.pure_map, PMF.pure_bind]
  step := by
    rintro ((⟨⟩ | ⟨⟩) | (e | (⟨⟩ | ⟨⟩)))
    case inr.inl => exact nomatch e
    all_goals ac_norm [run_answer, close_answer, res_step, SEC, SEC.res, otp_secure.sim]
    all_goals refine hom_ext fun ⟨x, s, r⟩ => ?_
    all_goals rcases s with _ | ⟨m, _ | c⟩
    all_goals simp [SEC.handler, otp_secure.sim.handler, unev, Function.comp_def, PMF.pure_bind, PMF.pure_map]
    all_goals simp only [runE]
    all_goals ac_norm [close_answer, SEC, SEC.res, subst, Prog.whiskerLeft, Prog.precomp, Prog.comp]
    all_goals simp [SEC.handler, unev, Function.comp_def, PMF.pure_bind, PMF.pure_map, PMF.map_comp]
    simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
end ideal

end ACOtp.Lang
