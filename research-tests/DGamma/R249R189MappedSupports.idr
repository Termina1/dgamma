module DGamma.R249R189MappedSupports

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249NativeCanonicalDone
import DGamma.R249R189CapitalsForStep
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Match the support sets at the two produced canonical projections.
||| The order words are different; this transports actual membership only.
public export
0 r249R189MappedSupports :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step)) ->
  currentNameBijection (endpointRenaming inputs) = identityNameBijection ->
  MappedCanonicalSupportOrders Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (restoredIndependentTrace False) (blockSwapTrace step) (currentNameBijection (endpointRenaming inputs))
    (canonicalSchedule (fst (r249R189CapitalsForStep step))) (canonicalSchedule (snd (r249R189CapitalsForStep step)))
r249R189MappedSupports step inputs identity = MkMappedCanonicalSupportOrders
  (\selected, present => replace {p = \actor => Elem actor [1,0]}
    (sym (cong (\renaming => renameForward renaming selected) identity)) (exchange present))
  (\selected, present => replace {p = \actor => Elem actor [0,1]}
    (sym (cong (\renaming => renameBackward renaming selected) identity)) (exchange present))
  where
    0 exchange : {selected, x, y : Nat} -> Elem selected [x,y] -> Elem selected [y,x]
    exchange Here = There Here
    exchange (There atBack) = case atBack of
      Here => Here
      There absent => absurd absent
