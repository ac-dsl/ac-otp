/-
# The one-time pad in ac-lang

The same claim as `Secure.lean`, written in the language; the only file of this repo that imports
`ACLang`. The specification is 90 lines against `Defs.lean`'s 230, and it elaborates as written:
`KEY`, which Eve cannot reach, is blocked by the generated `KEY.skip`.

**Its statement is not phase 3's.** `otp_secure.statement` has the same shape as `otp_constructs`
(checked below by `rfl`): `[KEY, AUT]` paired by the core's `pair`, the protocol, `SEC`, the blockers
side by side, the simulator behind a relay, errors `0`. But its systems are the generated ones: faces
are `CIface`s with inductive ports (`SEC.A.Tag.Send`), each resource is its handler's resource
read on the core's sum (`(CIface.unsum N.res).toConv`), each party a compiled handler. So it is
neither `rfl` nor `of_equiv` to phase 3. It is proved below, `otp_secure_holds`, with the standard
axioms, by fusing each world into one classical resource and coupling the two (`couple`): the proof
states the coupling, and proves the pad's own three equations.
-/
import ACLang
import ACClassical.Coupling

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

Each world is fused into one classical resource (`fuse_q`, ac-helpers): the proof is a chain of
lemmas proved once, and no world's step is computed. The pad is then a coupling between the two
(`couple`, ac-classical): from the ideal world's state (the simulator's draw `c`, `SEC`'s message
`s`, delivered or not, `r`) to the real one's (`AUT`'s ciphertext, delivered or not, `KEY`'s key),
as in `Secure.lean`, up to the normaliser that forgets the simulator's draw while nothing was sent.
`couple` computes the coupling's equations from the code, port by port; what it leaves is the pad
itself: a key that unmasks, and a uniform key that masks. Availability: the simulator against the
blockers is `SEC`'s blocker (`couple_map`). -/

section proof
open CategoryTheory MonoidalCategory AC

/-- The real world's adversary interface. -/
abbrev ER := (KEY.E G).iface ⊕ᵢ (AUT.E G).iface

/-- The statement's simulator. -/
abbrev σG := (otp_secure.sim G).comp (AC.Converter.relay
    (⟨id, by ports_rfl, by ports_rfl⟩ : AC.Relabel ((KEY.E G).sum (AUT.E G)).iface ((KEY.E G).iface ⊕ᵢ (AUT.E G).iface)))

/-- The normaliser: the simulator's draw is forgotten while nothing was sent. -/
def νG : Option G × Option G × Bool × PUnit → PMF (Option G × Option G × Bool × PUnit)
  | (c, s, r, u) => PMF.pure (if s.isSome then c else none, s, r, u)

/-- The coupling: from the simulator's draw and `SEC`'s message, `AUT`'s ciphertext and `KEY`'s key. -/
def κG : Option G × Option G × Bool × PUnit → PMF (Option G × Bool × G × PUnit)
  | (_, none, r, _) => (PMF.uniformOfFintype G).map fun k => (none, r, k, ⟨⟩)
  | (none, some m, r, _) => (PMF.uniformOfFintype G).map fun k => (some (m + k), r, k, ⟨⟩)
  | (some c, some m, r, _) => PMF.pure (some c, r, c - m, ⟨⟩)

unseal_spec SEC otp_secure KEY AUT otp in
/-- **The generated worlds are equal**: fused, then coupled. -/
theorem ideal_equiv_real : (SEC G).comp (Converter.parR (SEC.H G).iface (σG G)) ≈
    ((KEY G).pair (AUT G)).comp ((otp G).parL (ER G)) := by
  couple (κG G) up to (νG G) [σG, ER, SEC, otp_secure, KEY, AUT, otp] with c s r
  all_goals first
    | simp [sub_sub_cancel]
    | (rw [← bind_uniform_equiv (Equiv.addLeft s)]; simp)

/-- **The pad is perfectly secure**, as the language states it. -/
theorem otp_secure_sec : AC.Secure Set.univ ((KEY G).pair (AUT G)) (otp G) (SEC G) (σG G) (fun _ => 0) :=
  fun D _ => by rw [AC.dist, resource_equiv_iff.1 (ideal_equiv_real G) D, sub_self, abs_zero]

omit [AddCommGroup G] in
unseal_spec KEY deliverA deliverS otp_secure in
/-- **The simulator commutes with blocking**: a flush delivers either way. -/
theorem simBlockG : (σG G).comp (((KEY.skip G).par (deliverA G)).comp (otp_secure.zeta G)) ≈ deliverS G := by
  couple_map (fun _ => PUnit.unit) [σG, otp_secure, KEY, deliverA, deliverS]

/-- **The claim of the language, proved**: from the generated systems, at error `0`. -/
theorem otp_secure_holds : otp_secure.statement G :=
  AC.Secure.available_of_equiv (otp_secure_sec G) (simBlockG G)

end proof

end ACOtp.Lang
