/-
# ac-otp: the one-time pad in ac-core

The example that drives the stack: Maurer's one-time pad, constructing a secure channel from an
authenticated channel and a shared key, proved against ac-core's definitions directly, in the
classical model `ACClassical.KlPMF`. `AGENTS.md` has the plan; findings go back to the packages
they concern.
-/
import AC
import ACClassical.KlPMF
