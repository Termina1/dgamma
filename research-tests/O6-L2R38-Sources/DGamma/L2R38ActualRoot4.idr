module DGamma.L2R38ActualRoot4

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35LeafSuffix
import DGamma.L2R36PlacedPair
import DGamma.L2R37LeafValid
import DGamma.L2R38ReturnedRoot4At
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Keep the actual original path as a dependent value instead of
||| forcing a closed AB conversion through the result projections.
||| The two append equations remain indexed by that physical path.
export
0 actualRoot4Exact :
  (aCut : SystemState Nat Bool (\key => Unit) Unit String **
   original : Transitions (siblingState 0) aCut ** ReturnedRoot4At original)
actualRoot4Exact = consume
  (singletonLeafValid (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair)
  actualSiblingPlacement
  where
    0 consume : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 original : Transitions (siblingState 0) aCut} ->
      (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} aCut = True) ->
      (payload : (cut : SystemState Nat Bool (\key => Unit) Unit String **
        route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
          (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
          [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
        final : SystemState Nat Bool (\key => Unit) Unit String **
        life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
        PlacedSiblingPair original
          (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
            (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))) ->
      (aCut : SystemState Nat Bool (\key => Unit) Unit String **
       original : Transitions (siblingState 0) aCut ** ReturnedRoot4At original)
    consume {aCut} {original} valid (_ ** route ** _ ** life ** placed) =
      (aCut ** original ** root4FromR36 route life placed valid)
