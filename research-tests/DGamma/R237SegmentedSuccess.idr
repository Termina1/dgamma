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
||| licenses this proof only; its Fired witnesses are deliberately distinct.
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
