module DGamma.L2R35ActualHistories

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
import DGamma.L2R30ReleaseBraid
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35ActualNeutral
import DGamma.L2R35NeutralHistories
import DGamma.L2R35HistoryBox
import Data.Fin
import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply both frozen discipline constructors and the generation mapping
||| to the actual extended BA trajectory with the genuine shared prefix.
||| The result retains the BA route, its exact checked suffix and both
||| the registration histories and the native generation correspondence.
export
0 actualDeferredHistories : (cut : SystemState Nat Bool (\key => Unit) Unit String **
  route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
  final : SystemState Nat Bool (\key => Unit) Unit String **
  life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
  RoutedHistoryBox (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
    (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace siblingOriginalRoute)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair)))
    (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace route)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))))
actualDeferredHistories = case actualDeferredNeutral of
  (cut ** route ** (braid, MkEmptyLeafReplay final life snapshot)) =>
    (cut ** route ** final ** life ** boxed siblingOriginalRoute originalNeutralPair route life)
  where
    0 boxed : {0 aCut, aEnd, bCut, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
      (oldRoute : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        [1,2] [(4, anchorComponent True), (5, anchorComponent False)] aCut) ->
      (oldLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] aCut aEnd) ->
      (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        [2,1] [(4, anchorComponent True), (5, anchorComponent False)] bCut) ->
      (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] bCut bEnd) ->
      RoutedHistoryBox (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
        (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace oldRoute)
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife)))
        (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace route)
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))
    boxed oldRoute oldLife route life = case neutralHistories oldRoute oldLife route life of
      (aDiscipline, bDiscipline, sameGenerations) => MkRoutedHistoryBox aDiscipline bDiscipline sameGenerations
