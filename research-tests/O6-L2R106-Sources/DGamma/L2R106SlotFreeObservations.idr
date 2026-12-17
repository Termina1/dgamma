module DGamma.L2R106SlotFreeObservations

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105IterationGeometry
import DGamma.L2R105RestrictedIteration
import DGamma.L2R106IterationWholeObservations
import DGamma.L2R106ReflexiveExternal
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt
import DGamma.L2R106WithoutSlot
import DGamma.L2R106SlotFreeIteration

%default total
%unbound_implicits off

export
0 slotFreeObservations : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (observe : DecEq Nat) ->
  {0 source, reached : UnslottedInput initialName initialKey initial} -> {0 successes : Nat} ->
  SlotFreeIteration ne ke source reached successes ->
  (SameExternalOrchestration observe (checkedTape source) (checkedTape reached),
    runtimeSnapshot (tapeDestination source) = runtimeSnapshot (tapeDestination reached),
    transitionCount (checkedTape source) = transitionCount (checkedTape reached))
slotFreeObservations observe {source} (InitialFiveAbsent _) = (reflexiveExternal observe (checkedTape source), Refl, Refl)
slotFreeObservations observe (IteratedFromFive _ _ _ itinerary) =
  case iterationWholeObservations observe itinerary of
    (alignment, snapshot) => (alignment, snapshot, fst (iterationGeometry itinerary))
