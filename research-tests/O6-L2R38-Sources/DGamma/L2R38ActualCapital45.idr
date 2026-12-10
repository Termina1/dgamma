module DGamma.L2R38ActualCapital45

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33ReachedRegistration
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35LeafSuffix
import DGamma.L2R36PlacedPair
import DGamma.L2R37LeafValid
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root45Append
import DGamma.L2R38ActualRoot45
import DGamma.L2R38SharedHistory
import DGamma.L2R38IntegrateRoot45
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Export one trajectory package, with actual original provenance and
||| both literal append chains. Nothing here quantifies over a target.
public export
0 Root45Evidence : Type
Root45Evidence =
  (oldAB : SystemState Nat Bool (\key => Unit) Unit String **
   original : Transitions (siblingState 0) oldAB **
   leftFrame : SharedNoChildFrame siblingPrefix original **
   run : ReturnedRoot4At original ** step5 : Root5OnStage (root4Appended run) **
   Root45Integration
     (appendTransitions (appendTransitions original
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root4Appended run))))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root5InRoot45 step5))))
     (appendTransitions (appendTransitions (priorReturnedBA run)
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5)))))

||| The closed capital consumes the same R36 returned payload as the
||| checked append producer. After choosing it once, all construction
||| uses its own original/BA prefixes and precisely those Root4/5 runs.
export
0 actualIntegratedRoot45 : Root45Evidence
actualIntegratedRoot45 = consume siblingOriginalRoute originalNeutralPair actualSiblingPlacement
  where
    0 finish : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 original : Transitions (siblingState 0) aCut} ->
      (left : SharedNoChildFrame siblingPrefix original) -> (run : ReturnedRoot4At original) ->
      (stage5 : Root5OnStage (root4Appended run)) -> Root45Evidence
    finish {aCut} {original} left run stage5 =
      (aCut ** original ** left ** run ** stage5 ** integrateReturned45 left run stage5)
    0 continue : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 original : Transitions (siblingState 0) aCut} ->
      (left : SharedNoChildFrame siblingPrefix original) -> (run : ReturnedRoot4At original) -> Root45Evidence
    continue left run = finish left run (MkRoot5OnStage (appendRoot5OnReturned run))
    0 consume : {0 cutAB, endAB : SystemState Nat Bool (\key => Unit) Unit String} ->
      (routeAB : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        [1,2] [(4, anchorComponent True), (5, anchorComponent False)] cutAB) ->
      (lifeAB : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cutAB endAB) ->
      (payload : (cut : SystemState Nat Bool (\key => Unit) Unit String **
        route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
          (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
          [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
        final : SystemState Nat Bool (\key => Unit) Unit String **
        life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
        PlacedSiblingPair
          (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace routeAB))
            (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) lifeAB))
          (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
            (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))) -> Root45Evidence
    consume routeAB lifeAB (_ ** route ** _ ** life ** placed) = continue
      (appendNoChildFrameLife
        (MkSharedNoChildFrame (releaseRouteTrace routeAB) Refl (releaseRouteChildFree routeAB)) lifeAB)
      (root4FromR36 route life placed
        (singletonLeafValid (fst fixtureDictionaries) (snd fixtureDictionaries) lifeAB))
