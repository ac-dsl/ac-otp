# ac-otp

Maurer's **one-time pad**, in the AC DSL, written **model-generically** (`model C` for any
`[ACClassical.ClassicalKernels C]`): from a shared uniform key and an authenticated channel, the pad
builds a secure channel at error `0` over any finite additive group, once for both `KlPMF` and
`QSys`. Also includes **`otp_abort`**: the one-time pad over a QKD-style abortable key
(`ACStd.KEY_ABORT G`), constructing `ACStd.SEC_ABORT G` so QKD protocols (`ac-bb84`, future E91)
compose directly with the pad without adapters or copies.

**Status: v0.1.0, done.** Standard axioms only; no `sorry`.

## The example

```lean
model C

protocol otp where
  assumes key  : KEY G                 -- from ACStd: a uniform key, read by Alice and Bob
  assumes chan : AUTH1 G               -- from ACStd: Eve sees the message, and says when to deliver it
  builds  sec  : SEC1 G                -- from ACStd: Eve sees only whether something was sent

  converter enc at A :=
    on out.Send m =>
      k <- key.Read
      chan.Send (m + k)
      reply out.Sent

  converter dec at B :=
    on out.Receive =>
      x <- chan.Receive
      k <- key.Read
      reply out.Got (x.map (· - k))

claim otp_secure : [ key : KEY G, chan : AUTH1 G ] -[ otp, 0 ]-> sec : SEC1 G
```

The claim elaborates to a construction of [`ac-core`](../ac-core) (`otp_secure.statement (C := C) G`),
and its proof holds for every `[ACClassical.ClassicalKernels C]` model (`KlPMF`, `QSys`, …):

```lean
theorem otp_secure_holds : otp_secure.statement (C := C) G := by
  by_coupling (κG G) up to (νG G) [SEC1, otp_secure, KEY, AUTH1, otp, deliver1, deliverSec1] with c s r
  all_goals first
    | simp [sub_sub_cancel]
    | (rw [← bind_uniform_equiv (Equiv.addLeft s)]; simp)
```

## Where to read

Everything is in one file, [`ACOtp/Lang.lean`](ACOtp/Lang.lean), in this order:

| Part | What |
|---|---|
| **Pre-shared pad** (`otp`, `otp_secure`, `otp_secure_holds`) | model-generic pad on `ACStd.{KEY, AUTH1, SEC1}` |
| **Composition** (`trunc`, `pipe_secure`, `pipe_secure_holds`) | key truncation, then the pad: a pipeline proved from its steps' proofs |
| **Abortable QKD pad** (`otp_abort`, `otp_abort_secure`, `otp_abort_secure_holds`) | pad over `ACStd.KEY_ABORT G` building `ACStd.SEC_ABORT G` at error `0` |

The language itself is documented in [`ac-lang/doc/lang.md`](../ac-lang/doc/lang.md).

## Building

```
./build.sh        # fetches Mathlib's cache on first run, shows only diagnostics; ~20 s with the stack built
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first so Lake does not compile Mathlib from source.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0 + Open-Weight AI Training License (`LicenseRef-A2OW-1.0`), see [`LICENSE`](LICENSE).
