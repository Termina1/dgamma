module DGamma.L2R72NativeSuffixExternal

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5Extensional
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R72PairedRetireExternal

%default total
%unbound_implicits off

||| Process only reached pairs in the inherited native Root/Retire suffix.
||| Every next lookup frame is derived by advancing the endpoint square.
export
0 nativeSuffixExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {oldStart, oldEnd, newStart, newEnd : SystemState name key value world error} ->
  {oldRun : Transitions oldStart oldEnd} -> {newRun : Transitions newStart newEnd} ->
  NativeSuffixFrames ne ke oldRun newRun ->
  (0 startFrame : RegistryExtensional name key world error value ne oldStart newStart) ->
  SameExternalOrchestration ne oldRun newRun
nativeSuffixExternal ne ke SuffixFramesEnd same = SameExternalOrchestrationEnd
nativeSuffixExternal ne ke (SuffixFramesRoot {oldBefore} {oldAfter} {newBefore} {newAfter} {oldRest} {newRest}
    root comp oldChecked newChecked valid free frames) same =
  MatchExternalInput (OInsert root Root comp)
    (Fired {before = oldBefore} {afterState = oldAfter} ne ke (OInsert root Root comp) OInsertTag oldChecked) oldRest (RootInsertStep Refl)
    (Fired {before = newBefore} {afterState = newAfter} ne ke (OInsert root Root comp) OInsertTag newChecked) newRest (RootInsertStep Refl)
    Refl Refl (nativeSuffixExternal ne ke frames
      (nativeRootFrameEndpoint ne ke root comp oldBefore oldAfter newBefore newAfter oldChecked newChecked valid free same))
nativeSuffixExternal ne ke (SuffixFramesRetire {oldBefore} {oldAfter} {newBefore} {newAfter} {oldRest} {newRest}
    actor tag oldChecked newChecked valid frames) same =
  pairedRetireExternal ne ke actor tag oldBefore oldAfter newBefore newAfter oldChecked newChecked oldRest newRest same
    (nativeSuffixExternal ne ke frames
      (nativeRetireFrameEndpoint ne ke actor tag oldBefore oldAfter newBefore newAfter oldChecked newChecked valid same))
