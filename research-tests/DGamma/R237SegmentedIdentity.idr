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

||| Extend suffix equality with exactly the retained original tape. The
||| reference run must split literally at that prefix; same prefix action
||| words are not the hypothesis and are not used in the proof.
public export
0 r237SegmentedAssemblyIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, cut, end : SystemState name key value world error} -> (originalFront : Transitions first cut) ->
  {rr, rl, rs : List (Action name key value world error)} ->
  (out : SegmentedReplay name key world error value nameEq keyEq originalFront rr rl rs) ->
  (refSuffix : Transitions cut end) -> AlignedTransitions name key world error value nameEq keyEq refSuffix ->
  macroNativeWord refSuffix = rr ++ rl ++ rs ->
  (reference : Transitions first end) -> appendTransitions originalFront refSuffix = reference ->
  the (finish : SystemState name key value world error ** Transitions first finish) (end ** reference) =
    (alignedReplayEnd (replaySuffix out) ** reachedTape out)
r237SegmentedAssemblyIdentity {name} {key} {world} {error} {value} nameEq keyEq {first} {cut} {end}
  originalFront out refSuffix aligned words reference split =
  trans (cong (\run => (end ** run)) (sym split))
    (trans (cong prefixBoth (r237SegmentedSuffixIdentity nameEq keyEq out refSuffix aligned words))
      (cong (\run => (alignedReplayEnd (replaySuffix out) ** run)) (sym (reachedAssembly out))))
  where
    0 prefixBoth : (finish : SystemState name key value world error ** Transitions cut finish) ->
      (finish : SystemState name key value world error ** Transitions first finish)
    prefixBoth (finish ** tail) = (finish ** appendTransitions originalFront tail)

||| Reindex proof capital at the exact reached tape, when the actual
||| reference supplies the same-dictionary suffix and literal front split.
||| This transports a property only at the identical dependent endpoint and
||| native transitions; it never manufactures a property by word equality alone.
public export
0 r237SegmentedAssemblyTransport : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, cut, end : SystemState name key value world error} -> (originalFront : Transitions first cut) ->
  {rr, rl, rs : List (Action name key value world error)} ->
  (out : SegmentedReplay name key world error value nameEq keyEq originalFront rr rl rs) ->
  (refSuffix : Transitions cut end) -> AlignedTransitions name key world error value nameEq keyEq refSuffix ->
  macroNativeWord refSuffix = rr ++ rl ++ rs ->
  (reference : Transitions first end) -> appendTransitions originalFront refSuffix = reference ->
  (Property : (finish : SystemState name key value world error) -> Transitions first finish -> Type) ->
  Property end reference -> Property (alignedReplayEnd (replaySuffix out)) (reachedTape out)
r237SegmentedAssemblyTransport nameEq keyEq originalFront out refSuffix aligned words reference split prop refProof =
  replace {p = \run => prop (DPair.fst run) (DPair.snd run)}
    (r237SegmentedAssemblyIdentity nameEq keyEq originalFront out refSuffix aligned words reference split) refProof
