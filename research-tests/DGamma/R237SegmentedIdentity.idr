module DGamma.R237SegmentedIdentity

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R237SegmentedReplay
import DGamma.R237AlignedTapeIdentity
import DGamma.R237SegmentedGeometry
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of a successful segmented suffix and an independently aligned
||| reference suffix at the same actual cut. The reference must consume the
||| whole ordered word with literally the same evaluator dictionaries.
public export
0 r237SegmentedSuffixIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, cut, end : SystemState name key value world error} -> {originalFront : Transitions first cut} ->
  {rr, rl, rs : List (Action name key value world error)} ->
  (out : SegmentedReplay name key world error value nameEq keyEq originalFront rr rl rs) ->
  (reference : Transitions cut end) -> AlignedTransitions name key world error value nameEq keyEq reference ->
  macroNativeWord reference = rr ++ rl ++ rs ->
  the (finish : SystemState name key value world error ** Transitions cut finish) (end ** reference) =
    (alignedReplayEnd (replaySuffix out) ** appendTransitions (alignedReplayTrace (replayRight out))
      (appendTransitions (alignedReplayTrace (replayLeft out)) (alignedReplayTrace (replaySuffix out))))
r237SegmentedSuffixIdentity {name} {key} {world} {error} {value} nameEq keyEq {cut} {rr} {rl} {rs} out reference aligned words =
  r237AlignedWordIdentity nameEq keyEq aligned
    (r237AlignedAppend (alignedReplayDictionaries (replayRight out))
      (r237AlignedAppend (alignedReplayDictionaries (replayLeft out)) (alignedReplayDictionaries (replaySuffix out))))
    (trans words (sym (assembleWord (replayRight out) (replayLeft out) (replaySuffix out))))
  where
    0 assembleWord : (right : MacroAlignedReplay name key world error value nameEq keyEq cut rr) ->
      (left : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd right) rl) ->
      (suffix : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd left) rs) ->
      macroNativeWord (appendTransitions (alignedReplayTrace right)
        (appendTransitions (alignedReplayTrace left) (alignedReplayTrace suffix))) = rr ++ rl ++ rs
    assembleWord right left suffix = trans (r237NativeWordAppend (alignedReplayTrace right)
      (appendTransitions (alignedReplayTrace left) (alignedReplayTrace suffix)))
      (cong2 (++) (alignedReplayExactWord right)
        (trans (r237NativeWordAppend (alignedReplayTrace left) (alignedReplayTrace suffix))
          (cong2 (++) (alignedReplayExactWord left) (alignedReplayExactWord suffix))))
