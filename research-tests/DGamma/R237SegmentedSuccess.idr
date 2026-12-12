module DGamma.R237SegmentedSuccess

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R223Lockstep
import DGamma.R237SegmentedReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the actual Just produced by a local check. The aligned reference
||| licenses this proof only; its Fired witnesses are independently
||| obtained. Same word and dictionaries allow literal tape identity.
export
0 r237LocalReplaySuccess : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, end : SystemState name key value world error} ->
  (reference : Transitions first end) ->
  AlignedTransitions name key world error value nameEq keyEq reference ->
  (requests : List (Action name key value world error)) -> macroNativeWord reference = requests ->
  (reached : MacroAlignedReplay name key world error value nameEq keyEq first requests **
    (macroReplayRequestsAligned nameEq keyEq first requests = Just reached,
     alignedReplayEnd reached = end, NativeLockstep reference (alignedReplayTrace reached)))
r237LocalReplaySuccess {name} {key} {world} {error} {value} nameEq keyEq {first} {end} reference aligned requests word =
  observe (macroReplayRequestsAligned nameEq keyEq first requests) Refl
    (trans (cong (\script => map alignedReplayEnd (macroReplayRequestsAligned nameEq keyEq first script)) (sym word))
      (r222AlignedInterpreterReaches nameEq keyEq reference aligned))
  where
    0 observe : (actual : Maybe (MacroAlignedReplay name key world error value nameEq keyEq first requests)) ->
      macroReplayRequestsAligned nameEq keyEq first requests = actual ->
      map alignedReplayEnd actual = Just end ->
      (reached : MacroAlignedReplay name key world error value nameEq keyEq first requests **
        (macroReplayRequestsAligned nameEq keyEq first requests = Just reached,
         alignedReplayEnd reached = end, NativeLockstep reference (alignedReplayTrace reached)))
    observe Nothing _ success = case success of Refl impossible
    observe (Just reached) computed success =
      (reached ** (computed, justInjective success,
        lockstepFromAlignedWord nameEq keyEq aligned (alignedReplayDictionaries reached)
          (trans word (sym (alignedReplayExactWord reached)))))

||| Three actual Just observations assemble to one actual Just. This is a
||| computation law for the segmented interpreter, not equality with a reference.
export
0 r237ReplaySegmentsJust : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, cut : SystemState name key value world error} -> (originalFront : Transitions first cut) ->
  {rightRequests, leftRequests, suffixRequests : List (Action name key value world error)} ->
  (right : MacroAlignedReplay name key world error value nameEq keyEq cut rightRequests) ->
  (left : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd right) leftRequests) ->
  (suffix : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd left) suffixRequests) ->
  macroReplayRequestsAligned nameEq keyEq cut rightRequests = Just right ->
  macroReplayRequestsAligned nameEq keyEq (alignedReplayEnd right) leftRequests = Just left ->
  macroReplayRequestsAligned nameEq keyEq (alignedReplayEnd left) suffixRequests = Just suffix ->
  r237ReplaySegments nameEq keyEq cut originalFront rightRequests leftRequests suffixRequests =
  Just (MkSegmentedReplay right left suffix
    (appendTransitions originalFront (appendTransitions (alignedReplayTrace right)
      (appendTransitions (alignedReplayTrace left) (alignedReplayTrace suffix)))) Refl)
r237ReplaySegmentsJust nameEq keyEq originalFront right left suffix positiveR positiveL positiveS =
  rewrite positiveR in rewrite positiveL in rewrite positiveS in Refl

||| Establish success by local reference languages at the three cuts.
||| The claim includes the interpreter's own output plus the actual cut
||| states, not replacement by any of the reference tapes.
export
0 r237SegmentsFromLocalReferences : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, cut, rightEnd, leftEnd, finalEnd : SystemState name key value world error} ->
  (originalFront : Transitions first cut) ->
  (rightRequests, leftRequests, suffixRequests : List (Action name key value world error)) ->
  (refRight : Transitions cut rightEnd) -> (refLeft : Transitions rightEnd leftEnd) ->
  (refSuffix : Transitions leftEnd finalEnd) ->
  AlignedTransitions name key world error value nameEq keyEq refRight ->
  AlignedTransitions name key world error value nameEq keyEq refLeft ->
  AlignedTransitions name key world error value nameEq keyEq refSuffix ->
  macroNativeWord refRight = rightRequests -> macroNativeWord refLeft = leftRequests ->
  macroNativeWord refSuffix = suffixRequests ->
  (reached : SegmentedReplay name key world error value nameEq keyEq originalFront rightRequests leftRequests suffixRequests **
    (r237ReplaySegments nameEq keyEq cut originalFront rightRequests leftRequests suffixRequests = Just reached,
     alignedReplayEnd (replayRight reached) = rightEnd, alignedReplayEnd (replayLeft reached) = leftEnd,
     alignedReplayEnd (replaySuffix reached) = finalEnd))
r237SegmentsFromLocalReferences {name} {key} {world} {error} {value} nameEq keyEq {first} {cut}
  originalFront rightRequests leftRequests suffixRequests refRight refLeft refSuffix ra la sa rw lw sw =
  afterRight (r237LocalReplaySuccess nameEq keyEq refRight ra rightRequests rw) refLeft refSuffix la sa lw sw
  where
    0 finish : {finalEnd : SystemState name key value world error} ->
      (right : MacroAlignedReplay name key world error value nameEq keyEq cut rightRequests) ->
      macroReplayRequestsAligned nameEq keyEq cut rightRequests = Just right ->
      (left : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd right) leftRequests) ->
      macroReplayRequestsAligned nameEq keyEq (alignedReplayEnd right) leftRequests = Just left ->
      (refTail : Transitions (alignedReplayEnd left) finalEnd) ->
      AlignedTransitions name key world error value nameEq keyEq refTail ->
      macroNativeWord refTail = suffixRequests ->
      (reached : SegmentedReplay name key world error value nameEq keyEq originalFront rightRequests leftRequests suffixRequests **
        (r237ReplaySegments nameEq keyEq cut originalFront rightRequests leftRequests suffixRequests = Just reached,
         alignedReplayEnd (replayRight reached) = alignedReplayEnd right,
         alignedReplayEnd (replayLeft reached) = alignedReplayEnd left, alignedReplayEnd (replaySuffix reached) = finalEnd))
    finish right cr left cl refTail ta tw = case r237LocalReplaySuccess nameEq keyEq refTail ta suffixRequests tw of
      (suffix ** (cs, endpoint, _)) => (MkSegmentedReplay right left suffix
        (appendTransitions originalFront (appendTransitions (alignedReplayTrace right)
          (appendTransitions (alignedReplayTrace left) (alignedReplayTrace suffix)))) Refl **
        (r237ReplaySegmentsJust nameEq keyEq originalFront right left suffix cr cl cs, Refl, Refl, endpoint))

    0 afterLeft : {leftEnd, finalEnd : SystemState name key value world error} ->
      (right : MacroAlignedReplay name key world error value nameEq keyEq cut rightRequests) ->
      macroReplayRequestsAligned nameEq keyEq cut rightRequests = Just right ->
      {ref : Transitions (alignedReplayEnd right) leftEnd} ->
      (left : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd right) leftRequests **
       (macroReplayRequestsAligned nameEq keyEq (alignedReplayEnd right) leftRequests = Just left,
        alignedReplayEnd left = leftEnd, NativeLockstep ref (alignedReplayTrace left))) ->
      (refTail : Transitions leftEnd finalEnd) -> AlignedTransitions name key world error value nameEq keyEq refTail ->
      macroNativeWord refTail = suffixRequests ->
      (reached : SegmentedReplay name key world error value nameEq keyEq originalFront rightRequests leftRequests suffixRequests **
        (r237ReplaySegments nameEq keyEq cut originalFront rightRequests leftRequests suffixRequests = Just reached,
         alignedReplayEnd (replayRight reached) = alignedReplayEnd right, alignedReplayEnd (replayLeft reached) = leftEnd,
         alignedReplayEnd (replaySuffix reached) = finalEnd))
    afterLeft right cr (left ** (cl, Refl, _)) refTail ta tw = finish right cr left cl refTail ta tw

    0 afterRight : {rightEnd, leftEnd, finalEnd : SystemState name key value world error} ->
      {ref : Transitions cut rightEnd} ->
      (right : MacroAlignedReplay name key world error value nameEq keyEq cut rightRequests **
       (macroReplayRequestsAligned nameEq keyEq cut rightRequests = Just right,
        alignedReplayEnd right = rightEnd, NativeLockstep ref (alignedReplayTrace right))) ->
      (refNext : Transitions rightEnd leftEnd) -> (refTail : Transitions leftEnd finalEnd) ->
      AlignedTransitions name key world error value nameEq keyEq refNext ->
      AlignedTransitions name key world error value nameEq keyEq refTail ->
      macroNativeWord refNext = leftRequests -> macroNativeWord refTail = suffixRequests ->
      (reached : SegmentedReplay name key world error value nameEq keyEq originalFront rightRequests leftRequests suffixRequests **
        (r237ReplaySegments nameEq keyEq cut originalFront rightRequests leftRequests suffixRequests = Just reached,
         alignedReplayEnd (replayRight reached) = rightEnd, alignedReplayEnd (replayLeft reached) = leftEnd,
         alignedReplayEnd (replaySuffix reached) = finalEnd))
    afterRight (right ** (cr, Refl, _)) refNext refTail na ta nw tw =
      afterLeft right cr (r237LocalReplaySuccess nameEq keyEq refNext na leftRequests nw) refTail ta tw

||| Split a license on an actual located window using its literal global
||| decomposition. The complete window includes the selected Begin;
||| the suffix need not.
export
0 r237AlignedWindowAndSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, end : SystemState name key value world error} -> {run : Transitions first end} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  AlignedTransitions name key world error value nameEq keyEq run ->
  (AlignedTransitions name key world error value nameEq keyEq (r237CompleteBlock window),
   AlignedTransitions name key world error value nameEq keyEq (traceAfterBlock window))
r237AlignedWindowAndSuffix {name} {key} {world} {error} {value} {nameEq} {keyEq} window aligned =
  alignedAppendSplit (r237CompleteBlock window) (traceAfterBlock window)
    (Builtin.snd (alignedAppendSplit (traceBeforeBlock window)
      (appendTransitions (r237CompleteBlock window) (traceAfterBlock window))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym (blockDecomposition window)) aligned)))
