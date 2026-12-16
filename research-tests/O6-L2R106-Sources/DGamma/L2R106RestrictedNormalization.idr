module DGamma.L2R106RestrictedNormalization

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R106UnslottedInput
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106NoLiteralSuccess
import DGamma.L2R106ReachedChecks

%default total
%unbound_implicits off

||| Only for the restricted width-five R103 move. The reached input owns
||| its literal availability trail, not a reconstruction from a digest.
public export
record RestrictedNormalization {0 initialName : DecEq Nat} {0 initialKey : DecEq Bool}
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} (0 ne : DecEq Nat) (0 ke : DecEq Bool)
    (0 source, reached : UnslottedInput initialName initialKey initial) (0 successes : Nat) where
  constructor MkRestrictedNormalization
  retainedRun : SlotFreeIteration ne ke source reached successes
  0 wholeExternal : (observe : DecEq Nat) -> SameExternalOrchestration observe (checkedTape source) (checkedTape reached)
  0 orderedSnapshot : runtimeSnapshot (tapeDestination source) = runtimeSnapshot (tapeDestination reached)
  0 wholeCount : transitionCount (checkedTape source) = transitionCount (checkedTape reached)
  0 reachedUnique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) initialName initialKey (checkedTape reached)
  0 reachedChecks : ReachedChecks ne ke source reached successes
  0 terminalExclusion : NoLiteralSuccess ne ke reached
