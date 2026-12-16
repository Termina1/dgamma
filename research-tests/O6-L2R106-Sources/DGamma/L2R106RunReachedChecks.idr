module DGamma.L2R106RunReachedChecks

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RestrictedIteration
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt
import DGamma.L2R106WithoutSlot
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106PositiveReachedChecks
import DGamma.L2R106ReachedChecks

%default total
%unbound_implicits off

||| The unchanged tape cases consume exactly the two source premises;
||| the positive case reads the attained checks from the last success.
export
0 runReachedChecks : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, reached : UnslottedInput initialName initialKey initial} -> {0 successes : Nat} ->
  SlotFreeIteration ne ke source reached successes -> ReachedChecks ne ke source reached successes
runReachedChecks (InitialFiveAbsent _) = ((\_, _, valid => valid), (\phase => phase))
runReachedChecks (IteratedFromFive _ _ _ (IterationStopped _ _ _)) = ((\_, _, valid => valid), (\phase => phase))
runReachedChecks (IteratedFromFive _ _ _ taken@(IterationStep _ _ _)) = positiveReachedChecks taken
