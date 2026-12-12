module DGamma.L2R51ActualIteratorReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51ActualBase
import DGamma.L2R51ParentIteratorOutcomes

%default total
%unbound_implicits off

||| Exercise A11 with a real nonempty stage at cut3, physically embedded
||| before the native removal and ordered root suffix. Return the stage
||| chosen by A11 as its source and preserve both actual evaluator results.
export
0 r44FirstIteratorReplay :
  (the (SiblingRouteBasis -> Type) (\base =>
    (target : IteratorStage Nat Bool Unit String (\key => Unit) 0
      (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) **
     source : IteratorStage Nat Bool Unit String (\key => Unit) 0
      (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) **
     (state : EffectState Nat Bool (\key => Unit) Unit) ->
       (iteratorStageOutcome target state = iteratorStageOutcome (DPair.fst (fst siblingActualIteratorYields)) state,
        iteratorStageOutcome source state = iteratorStageOutcome (DPair.fst (fst siblingActualIteratorYields)) state)))) r44SiblingBasis
r44FirstIteratorReplay = use r44SiblingBasis r44BaseOccurrenceReplay
  where
    0 liftPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
      {0 first, cut, end, before, after : SystemState name key value world error} ->
      (past : Transitions first cut) -> (future : Transitions cut end) ->
      (edge : Transition before after) -> OccursIn edge past -> OccursIn edge (appendTransitions past future)
    liftPrefix NoTransitions future edge missing = void (noOccurrenceInEmpty missing)
    liftPrefix (MoreTransitions _ rest) future edge OccursHere = OccursHere
    liftPrefix (MoreTransitions _ rest) future edge (OccursLater later) = OccursLater (liftPrefix rest future edge later)
    0 embedActual : {0 end : SystemState Nat Bool (\key => Unit) Unit String} -> (rest : Transitions (siblingState 10) end) ->
      (stage : IteratorStage Nat Bool Unit String (\key => Unit) 0 siblingPrefix) ->
      (chosen : IteratorStage Nat Bool Unit String (\key => Unit) 0 (appendTransitions siblingPrefix rest) **
       (state : EffectState Nat Bool (\key => Unit) Unit) -> iteratorStageOutcome chosen state = iteratorStageOutcome stage state)
    embedActual rest stage@(StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) =
      (embedIteratorStageOccurrence (liftPrefix siblingPrefix rest) stage ** \state => Refl)
    0 use : (base : SiblingRouteBasis) -> RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit)
      (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base)))
      (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) ->
      (target : IteratorStage Nat Bool Unit String (\key => Unit) 0
        (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) **
       source : IteratorStage Nat Bool Unit String (\key => Unit) 0
        (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) **
       (state : EffectState Nat Bool (\key => Unit) Unit) ->
        (iteratorStageOutcome target state = iteratorStageOutcome (DPair.fst (fst siblingActualIteratorYields)) state,
         iteratorStageOutcome source state = iteratorStageOutcome (DPair.fst (fst siblingActualIteratorYields)) state))
    use base replay = case embedActual (releaseRouteTrace (returnedRelease base)) (DPair.fst (fst siblingActualIteratorYields)) of
      (target ** exact) => (target ** replayIteratorStageOrigin replay 0 target **
        \state => (exact state, trans (sym (replayIteratorOutcomePreserved replay 0 target state)) (exact state)))
