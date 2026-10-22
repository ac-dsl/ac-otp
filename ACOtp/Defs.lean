/-
# The one-time pad: resources, protocol, simulator

Written by hand in ac-core's terms, in the classical model `KlPMF` (a morphism is a Markov kernel).
The pad works over any finite additive group `G`; `Bits n` is the instance of the claim.

* `KEY G`: a uniform key, drawn at `init`; Alice and Bob each read it. Eve has no port.
* `CHAN tap`: a one-shot channel. Alice sends once (later sends are ignored), Eve taps and sees
  `tap` of what was sent, Eve delivers, Bob receives (`none` until delivered).
  `AUT G` lets Eve see the message, `SEC G` only whether one was sent.
* `otp`: `enc` at Alice (read the key, send `m + k`), `dec` at Bob (receive, read the key, return
  `x - k`), as a local protocol, after regrouping the pair's ports by party.
* `sim`: on a tap, ask `SEC` whether something was sent; if so, show a uniform `c`, drawn once.
* `block`: nobody attacks, so Eve's only act is to deliver.

Systems are call-return and must answer every question, so the old spec's guards (`requires`)
become "ignore the question": a second send, or a delivery before any send, changes nothing.
-/
import AC
import ACClassical.KlPMF

open CategoryTheory MonoidalCategory AC ACClassical KlPMF

noncomputable section

namespace ACOtp

/-! ## Ports -/

/-- One port: asked an `I`, answering an `O`. -/
@[reducible] def port (I O : Type) : Interface KlPMF where
  Port := Unit
  In _ := .of I
  Out _ := .of O

/-- `Read => Value V`. -/
abbrev Read (V : Type) := port PUnit V
/-- `Send m => Sent`. -/
abbrev Send (M : Type) := port M PUnit
/-- `Recv => Got (Option M)`. -/
abbrev Recv (M : Type) := port PUnit (Option M)
/-- `Tap => Seen V`. -/
abbrev Tap (V : Type) := port PUnit V
/-- `Deliver => Done`; also the blocked interface, `Flush => Done`. -/
abbrev Deliver := port PUnit PUnit

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

/-- Bit strings, with xor as `+` (and as `-`). -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-! ## Resources -/

/-- Alice's and Bob's key ports. -/
abbrev KeyH := Read G ⊕ᵢ Read G

/-- **KEY**: a uniform key, drawn when the resource is prepared, shown to whoever reads it. -/
@[reducible] def KEY : Converter Interface.empty (KeyH G ⊕ᵢ Interface.empty) := Resource.toConv
  { State := .of G
    init := unifK G
    step
      | .inl (.inl _) | .inl (.inr _) => det fun (p : PUnit × G) => (p.2, p.2)
      | .inr e => e.elim }

/-- Alice's and Bob's channel ports. -/
abbrev ChanH (M : Type) := Send M ⊕ᵢ Recv M

/-- Eve's channel ports, where a tap shows a `V`. -/
abbrev ChanE (V : Type) := Tap V ⊕ᵢ Deliver

/-- **A one-shot channel**: the message, if sent, and whether it was delivered. A tap shows
`tap msg`. -/
@[reducible] def CHAN {M V : Type} (tap : Option M → V) :
    Converter Interface.empty (ChanH M ⊕ᵢ ChanE V) := Resource.toConv
  { State := .of (Option M × Bool)
    init := det fun _ => (none, false)
    step
      | .inl (.inl _) => det fun (p : M × (Option M × Bool)) => (PUnit.unit, (p.2.1.or (some p.1), p.2.2))
      | .inl (.inr _) => det fun (p : PUnit × (Option M × Bool)) =>
          (if p.2.2 then p.2.1 else none, p.2)
      | .inr (.inl _) => det fun (p : PUnit × (Option M × Bool)) => (tap p.2.1, p.2)
      | .inr (.inr _) => det fun (p : PUnit × (Option M × Bool)) =>
          (PUnit.unit, (p.2.1, p.2.2 || p.2.1.isSome)) }

/-- **AUT**: Eve sees the message. -/
abbrev AUT (M : Type) := CHAN (M := M) id

/-- **SEC**: Eve sees only whether a message was sent. -/
abbrev SEC (M : Type) := CHAN (M := M) Option.isSome

/-! ## The protocol -/

/-- **enc**, at Alice: read the key, send `m + k`. -/
@[reducible] def enc : Converter (Read G ⊕ᵢ Send G) (Send G) where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ :=
    .call (.inl ()) (.of G) (det fun (p : G × PUnit) => (p.1, PUnit.unit))
      (.call (.inr ()) (𝟙_ KlPMF) (det fun (p : G × G) => (PUnit.unit, p.1 + p.2))
        (.ret (det fun _ => (PUnit.unit, PUnit.unit))))

/-- **dec**, at Bob: receive `x`, read the key, return `x - k`. -/
@[reducible] def dec : Converter (Read G ⊕ᵢ Recv G) (Recv G) where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ :=
    .call (.inr ()) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
      (.call (.inl ()) (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
        (.ret (det fun (p : Option G × G) => (p.1.map (· - p.2), PUnit.unit))))

/-- The two parties. -/
abbrev AB : Parties := .both .one .one

/-- What each party uses: its key port and its channel port. -/
abbrev partyIn : AB.Party → Interface KlPMF
  | .inl _ => Read G ⊕ᵢ Send G
  | .inr _ => Read G ⊕ᵢ Recv G

/-- What each party offers. -/
abbrev partyOut : AB.Party → Interface KlPMF
  | .inl _ => Send G
  | .inr _ => Recv G

/-- **otp**: regroup the pair's ports by party, then `enc` at Alice and `dec` at Bob. -/
@[reducible] def otp : Converter (KeyH G ⊕ᵢ ChanH G) (ChanH G) :=
  (Converter.relay (Relabel.mid (Read G) (Read G) (Send G) (Recv G))).comp ((enc G).par (dec G))

omit [Fintype G] [Nonempty G] in
/-- `otp` is a local protocol: after the regrouping, one converter per party. It is stated with
`Parties.tensor` here and used as `enc ‖ dec`, because `Parties.tensor` is not reducible: through
it, the protocol's state is opaque to `simp`. -/
theorem otp_local : otp G = (Converter.relay (Relabel.mid (Read G) (Read G) (Send G) (Recv G))).comp
    (AB.tensor (H := partyIn G) (H' := partyOut G) fun
      | .inl _ => enc G
      | .inr _ => dec G) := rfl

/-! ## Simulator and blocking -/

/-- **The simulator**: on a tap, ask whether something was sent; if so, show `c`, drawn uniformly
the first time. Deliveries pass through. -/
@[reducible] def sim : Converter (ChanE Bool) (Interface.empty ⊕ᵢ ChanE (Option G)) where
  State := .of (Option G)
  init := det fun _ => none
  answer
    | .inl e => e.elim
    | .inr (.inl _) =>
        .call (.inl ()) (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
          (.ret <| ofKernel fun (p : Option G × Bool) =>
            if p.2 then
              match p.1 with
              | some c => PMF.pure (some c, some c)
              | none => (PMF.uniformOfFintype G).map fun c => (some c, some c)
            else PMF.pure (none, p.1))
    | .inr (.inr _) =>
        .call (.inr ()) (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
          (.ret (det fun (p : Option G × PUnit) => (PUnit.unit, p.1)))

/-- **Blocking**, in the real world: a flush delivers. -/
@[reducible] def blockR : Converter (Interface.empty ⊕ᵢ ChanE (Option G)) Deliver where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ := .call (.inr (.inr ())) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
    (.ret (det fun _ => (PUnit.unit, PUnit.unit)))

/-- **Blocking**, in the ideal world: a flush delivers. -/
@[reducible] def blockF : Converter (ChanE Bool) Deliver where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ := .call (.inr ()) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
    (.ret (det fun _ => (PUnit.unit, PUnit.unit)))

/-! ## The leaves' answers, as equations

`ac_unfold` keeps projections as they are, so each leaf converter that asks questions states its
answers here (`rfl`). -/

section answers

omit [Fintype G] [Nonempty G]

theorem enc_answer (j) : (enc G).answer j =
    .call (.inl ()) (.of G) (det fun (p : G × PUnit) => (p.1, PUnit.unit))
      (.call (.inr ()) (𝟙_ KlPMF) (det fun (p : G × G) => (PUnit.unit, p.1 + p.2))
        (.ret (det fun _ => (PUnit.unit, PUnit.unit)))) := rfl

theorem dec_answer (j) : (dec G).answer j =
    .call (.inr ()) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
      (.call (.inl ()) (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
        (.ret (det fun (p : Option G × G) => (p.1.map (· - p.2), PUnit.unit)))) := rfl

omit [AddCommGroup G] in
theorem blockR_answer (j) : (blockR G).answer j =
    .call (.inr (.inr ())) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
      (.ret (det fun _ => (PUnit.unit, PUnit.unit))) := rfl

theorem blockF_answer (j) : blockF.answer j =
    .call (.inr ()) (𝟙_ KlPMF) (det fun _ => (PUnit.unit, PUnit.unit))
      (.ret (det fun _ => (PUnit.unit, PUnit.unit))) := rfl

end answers

omit [AddCommGroup G] in
theorem sim_tap (j) : (sim G).answer (.inr (.inl j)) =
    .call (.inl ()) (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
      (.ret <| ofKernel fun (p : Option G × Bool) =>
        if p.2 then
          match p.1 with
          | some c => PMF.pure (some c, some c)
          | none => (PMF.uniformOfFintype G).map fun c => (some c, some c)
        else PMF.pure (none, p.1)) := rfl

omit [AddCommGroup G] in
theorem sim_deliver (j) : (sim G).answer (.inr (.inr j)) =
    .call (.inr ()) (.of (Option G)) (det fun (p : PUnit × Option G) => (p.2, PUnit.unit))
      (.ret (det fun (p : Option G × PUnit) => (PUnit.unit, p.1))) := rfl

/-! ## The worlds -/

/-- The assumed resource, `[KEY, AUT]`. -/
abbrev assumed := (KEY G).pair (AUT G)

/-- The real world: the protocol on the honest ports of `[KEY, AUT]`. -/
abbrev real := (assumed G).comp ((otp G).parL (Interface.empty ⊕ᵢ ChanE (Option G)))

/-- The ideal world: the simulator on Eve's ports of `SEC`. -/
abbrev ideal := (SEC G).comp (Converter.parR (ChanH G) (sim G))

end ACOtp
