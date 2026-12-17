module DGamma.L2R36SiblingInputs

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
import DGamma.L2R36SiblingCells
import DGamma.L2R36ReachedCells
import DGamma.L2R36InputCursor
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| First retain the real braid-prefix values, then extend them at the
||| boundary with each checker's actual Begin3/Finish3. These indices are
||| (prefix ++ release) ++ life, as produced by the incremental cursor.
export
0 siblingInputAdvance : (cut, final : SystemState Nat Bool (\key => Unit) Unit String) ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut) ->
  (0 braid : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
    (appendTransitions siblingPrefix (releaseRouteTrace route))) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final) ->
  ExactInputCursor (fst fixtureDictionaries)
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair))
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
siblingInputAdvance cut final route braid life = atBoundary siblingOriginalRoute originalNeutralPair route life braid
  where
    0 atBoundary : {0 aCut, aEnd, bCut, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
      (oldRun : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        [1,2] [(4, anchorComponent True), (5, anchorComponent False)] aCut) ->
      (oldLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] aCut aEnd) ->
      (newRun : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        [2,1] [(4, anchorComponent True), (5, anchorComponent False)] bCut) ->
      (newLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] bCut bEnd) ->
      (0 path : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) 1 (appendTransitions siblingPrefix (releaseRouteTrace oldRun))
        (appendTransitions siblingPrefix (releaseRouteTrace newRun))) ->
      ExactInputCursor (fst fixtureDictionaries)
        (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace oldRun))
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife))
        (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace newRun))
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) newLife))
    atBoundary {aCut} {aEnd} {bCut} {bEnd} oldRun oldLife newRun newLife path =
      extendExactInputByLife {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) {roster = [3]}
        {start = siblingState 0} {leftCut = aCut} {rightCut = bCut} {leftEnd = aEnd} {rightEnd = bEnd}
        {left = appendTransitions siblingPrefix (releaseRouteTrace oldRun)}
        {right = appendTransitions siblingPrefix (releaseRouteTrace newRun)}
        (exactInputFromBraid (fst fixtureDictionaries) {hops = 1}
          (appendTransitions siblingPrefix (releaseRouteTrace oldRun))
          (appendTransitions siblingPrefix (releaseRouteTrace newRun)) path) oldLife newLife

||| Consume H16 itself. The right cursor is owned by the returned BA
||| route and its returned Child3 lifespine. Its cell observations are
||| tied to that same reached index, not to the AB return value.
export
0 actualSiblingInputAdvance : (cut : SystemState Nat Bool (\key => Unit) Unit String **
  route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
  final : SystemState Nat Bool (\key => Unit) Unit String **
  life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
  (ExactInputCursor (fst fixtureDictionaries)
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair))
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)),
   SiblingFinishedCells final))
actualSiblingInputAdvance = case actualDeferredNeutral of
  (cut ** route ** (braid, MkEmptyLeafReplay final life snapshot)) =>
    (cut ** route ** final ** life ** (siblingInputAdvance cut final route braid life,
      reachedFinishedCells braid life))
