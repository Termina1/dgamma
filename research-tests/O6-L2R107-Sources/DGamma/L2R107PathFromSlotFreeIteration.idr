module DGamma.L2R107PathFromSlotFreeIteration

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RestrictedIteration
import DGamma.L2R106RequestAt
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106UnslottedInput
import DGamma.L2R106WithoutSlot
import DGamma.L2R107SelectedPath
import DGamma.L2R107PathFromRestrictedIteration

%default total
%unbound_implicits off

||| The absent-Five branch is the empty path. A found Five followed by
||| refusal at the first trial also gives an empty path, through R105.
export
0 pathFromSlotFreeIteration : {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, reached : UnslottedInput initialName initialKey initial} -> {0 successes : Nat} ->
  (0 itinerary : SlotFreeIteration ne ke source reached successes) -> SelectedPath ne ke source reached successes
pathFromSlotFreeIteration (InitialFiveAbsent _) = PathDone
pathFromSlotFreeIteration {source} (IteratedFromFive j _ _ itinerary) =
  restoreSource {slot = j + 5} source (pathFromRestrictedIteration itinerary)
  where
    0 restoreSource : {0 slot : Nat} -> {0 end : UnslottedInput initialName initialKey initial} -> {0 steps : Nat} ->
      (0 original : UnslottedInput initialName initialKey initial) ->
      (0 actual : SelectedPath ne ke (withoutSlot (requestAt original slot)) end steps) ->
      SelectedPath ne ke original end steps
    restoreSource (MkUnslottedInput _ _ _ _ _) actual = actual
