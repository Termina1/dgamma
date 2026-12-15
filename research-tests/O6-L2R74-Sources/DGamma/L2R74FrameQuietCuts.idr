module DGamma.L2R74FrameQuietCuts

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts

%default total
%unbound_implicits off

||| Both re-executed frame tapes contain only Root Insert and Retire.
||| Their guards reject before reading any state, for every seed payload.
export
0 frameQuietCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  {initial, oldStart, oldEnd, newStart, newEnd : SystemState name key value world error} ->
  {old : Transitions oldStart oldEnd} -> {new : Transitions newStart newEnd} ->
  (oldPast : Transitions initial oldStart) -> (newPast : Transitions initial newStart) ->
  (0 frames : NativeSuffixFrames ne ke old new) ->
  (ReleaseQuietCuts ne ke seed oldPast old, ReleaseQuietCuts ne ke seed newPast new)
frameQuietCuts ne ke seed oldPast newPast SuffixFramesEnd = (NativeCutEnd, NativeCutEnd)
frameQuietCuts ne ke seed oldPast newPast
    (SuffixFramesRoot {oldBefore} {oldAfter} {newBefore} {newAfter} actor component oldChecked newChecked _ _ later) =
  case frameQuietCuts ne ke seed
    (appendTransitions oldPast (MoreTransitions (Fired {before = oldBefore} {afterState = oldAfter} ne ke (OInsert actor Root component) OInsertTag oldChecked) NoTransitions))
    (appendTransitions newPast (MoreTransitions (Fired {before = newBefore} {afterState = newAfter} ne ke (OInsert actor Root component) OInsertTag newChecked) NoTransitions)) later of
      (left, right) => (NativeCutStep Refl left, NativeCutStep Refl right)
frameQuietCuts ne ke seed oldPast newPast
    (SuffixFramesRetire {oldBefore} {oldAfter} {newBefore} {newAfter} actor tag oldChecked newChecked _ later) =
  case frameQuietCuts ne ke seed
    (appendTransitions oldPast (MoreTransitions (Fired {before = oldBefore} {afterState = oldAfter} ne ke (ORetire actor) tag oldChecked) NoTransitions))
    (appendTransitions newPast (MoreTransitions (Fired {before = newBefore} {afterState = newAfter} ne ke (ORetire actor) tag newChecked) NoTransitions)) later of
      (left, right) => (NativeCutStep Refl left, NativeCutStep Refl right)
