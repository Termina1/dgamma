module DGamma.R239NeutralTail

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R237SegmentedReplay
import DGamma.R237SegmentedSuccess
import DGamma.R237SegmentedIdentity
import DGamma.R237SegmentedGeometry
import DGamma.R236NativeTape
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the right pair and the left singleton from real original edges.
||| Retain the checked prefix physically; only the three local actions are
||| re-evaluated. This function never receives a destination trajectory.
public export
r239ReplayTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, inserted, opened, finished : SystemState name key value world error} ->
  (cut : SystemState name key value world error) -> (front : Transitions first cut) ->
  (rootEdge : Transition cut inserted) -> (beginEdge : Transition inserted opened) ->
  (finishEdge : Transition opened finished) ->
  Maybe (SegmentedReplay name key world error value nameEq keyEq front
    [transitionAction beginEdge, transitionAction finishEdge] [transitionAction rootEdge] [])
r239ReplayTail nameEq keyEq cut front rootEdge beginEdge finishEdge =
  r237ReplaySegments nameEq keyEq cut front
    [transitionAction beginEdge, transitionAction finishEdge] [transitionAction rootEdge] []

||| Neutral three-cell success lemma. The equations license local reference
||| cells only; the witness is a Just observation of the genuine interpreter.
public export
0 r239TwoThenOneSuccess : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, cut, opened, finished, finalState : SystemState name key value world error} ->
  (front : Transitions first cut) -> (beginAct, finishAct, rootAct : Action name key value world error) ->
  (openCheck : checkedApplyAction @{nameEq} @{keyEq} beginAct cut = Just (LBeginTag, opened)) ->
  (finishCheck : checkedApplyAction @{nameEq} @{keyEq} finishAct opened = Just (LFinishTag, finished)) ->
  (rootCheck : checkedApplyAction @{nameEq} @{keyEq} rootAct finished = Just (OInsertTag, finalState)) ->
  (out : SegmentedReplay name key world error value nameEq keyEq front [beginAct, finishAct] [rootAct] [] **
    (r237ReplaySegments nameEq keyEq cut front [beginAct, finishAct] [rootAct] [] = Just out,
     alignedReplayEnd (replayRight out) = finished, alignedReplayEnd (replaySuffix out) = finalState))
r239TwoThenOneSuccess {name} {key} {world} {error} {value} nameEq keyEq {cut} {opened} {finished} {finalState}
  front beginAct finishAct rootAct openCheck finishCheck rootCheck =
  case r237SegmentsFromLocalReferences nameEq keyEq front [beginAct, finishAct] [rootAct] []
    (MoreTransitions (Fired nameEq keyEq beginAct LBeginTag openCheck)
      (MoreTransitions (Fired nameEq keyEq finishAct LFinishTag finishCheck) NoTransitions))
    (MoreTransitions (Fired nameEq keyEq rootAct OInsertTag rootCheck) NoTransitions) NoTransitions
    (AlignedStep beginAct LBeginTag openCheck _ (AlignedStep finishAct LFinishTag finishCheck NoTransitions AlignedEnd))
    (AlignedStep rootAct OInsertTag rootCheck NoTransitions AlignedEnd) AlignedEnd Refl Refl Refl of
      (out ** (computed, rightEnd, _, end)) => (out ** (computed, rightEnd, end))
