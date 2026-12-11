# ac-otp

Maurer's **one-time pad**, in the AC DSL: from a shared uniform key and an authenticated channel,
the pad builds a secure channel, at error `0`, over any finite additive group. The smallest complete
example of the stack: a specification, a claim, and its proof.

**Status: v0.1.0, done.** Standard axioms only; no `sorry`.

## The example

```lean
protocol otp where
  assumes key  : KEY G                 -- a uniform key, read by Alice and Bob
  assumes chan : AUT G                 -- Eve sees the message, and says when to deliver it
  builds  sec  : SEC G                 -- Eve sees only whether something was sent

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

claim otp_secure : [ key : KEY G, chan : AUT G ] -[ otp, 0 ]-> sec : SEC G
where
  simulator sim := ...                 -- shows Eve a fresh uniform "ciphertext" once something is sent
```

The claim elaborates to a construction of [`ac-core`](../ac-core) (`otp_secure.statement`), and
its proof is three lines: couple the two worlds, then the pad's own algebra.

```lean
theorem otp_secure_holds : otp_secure.statement G := by
  by_coupling (κG G) up to (νG G) [SEC, otp_secure, KEY, AUT, otp, deliverA, deliverS] with c s r
  all_goals first
    | simp [sub_sub_cancel]
    | (rw [← bind_uniform_equiv (Equiv.addLeft s)]; simp)
```

## Where to read

Everything is in one file, [`ACOtp/Lang.lean`](ACOtp/Lang.lean), in this order:

| Part | What |
|---|---|
| **Specification** (`KEY`, `AUT`, `SEC`, `otp`, `otp_secure`) | the resources, the protocol, the claim: read these first |
| **Proof** (`κG`, `νG`, `otp_secure_holds`) | the coupling from the ideal to the real world, and the proof |
| **Composition** (`trunc`, `pipe_secure`, `pipe_secure_holds`) | key truncation, then the pad: a pipeline proved from its steps' proofs, `otp_secure_holds` reused verbatim |

The language itself is documented in [`ac-lang/doc/lang.md`](../ac-lang/doc/lang.md).

## Building

```
./build.sh        # diagnostics only; about 20 s with the stack built
```

## Where it sits

```
ac-core  ←  ac-lang  ←  ac-classical  ←  ac-quantum
                          ↑       ↑           ↑
                       ac-otp  ac-schnorr   ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; a model package gives the language its
meaning (`ac-classical`: probability, `PMF`; `ac-quantum`: quantum channels, physlib); `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples. Each is its own repository; clone them side by side
(the `path`s in `lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
