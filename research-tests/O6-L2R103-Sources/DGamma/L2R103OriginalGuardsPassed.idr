module DGamma.L2R103OriginalGuardsPassed

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R3ForcedClosure
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth

%default total
%unbound_implicits off

||| Evidence on the literal original tape, in the form R102 consumes.
public export
record OriginalGuardsPassed {a, z : SystemState Nat Bool (\_ => Unit) Unit String}
  (ne : DecEq Nat) (ke : DecEq Bool) (tape : Transitions a z) (slot : Nat) where
  constructor MkOriginalGuardsPassed
  0 originalForced : ForcedOnTrace ne ke (nativeTrailOfChain tape) slot
  0 originalPhaseAccepted : phaseScanOk ne ke (nativeTrailOfChain tape) = True
