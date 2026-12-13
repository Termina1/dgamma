module DGamma.R242SegmentedIdentity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R237SegmentedReplay
import DGamma.R237SegmentedSuccess
import DGamma.R237SegmentedIdentity
import DGamma.R242Segments
import DGamma.R242SegmentLicenses
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Observe the actual segmented interpreter. Its third input is the old
||| request suffix, not a word inferred from what the interpreter returns.
||| Equality compares the dependent endpoint and literal full native tape.
public export
0 r242ReplayOnSegments :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  (front : Transitions initial cut) -> (originalTail : Transitions oldTailStart originalEnd) ->
  (actor, root : name) -> (component : Component key value world error) ->
  (reached : Transitions initial reachedEnd) ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq front originalTail actor root component reached) ->
  (out : SegmentedReplay name key world error value nameEq keyEq front
      [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail) **
    (r237ReplaySegments nameEq keyEq cut front [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail) = Just out,
     the (end : SystemState name key value world error ** Transitions initial end) (reachedEnd ** reached) =
       (alignedReplayEnd (replaySuffix out) ** reachedTape out),
     alignedReplayEnd (replayRight out) = segmentLifeEnd segments,
     alignedReplayEnd (replayLeft out) = segmentRootEnd segments))
r242ReplayOnSegments {name} {key} {world} {error} {value} nameEq keyEq
    {initial} {cut} {reachedEnd} front originalTail actor root component reached segments =
  fromLicenses (r242SegmentLicenses segments)
  where
    0 life : Transitions cut (segmentLifeEnd segments)
    life = MoreTransitions (segmentOpening segments) (MoreTransitions (segmentFinishing segments) NoTransitions)

    0 singletonRoot : Transitions (segmentLifeEnd segments) (segmentRootEnd segments)
    singletonRoot = MoreTransitions (segmentRoot segments) NoTransitions

    0 fullSuffix : Transitions cut reachedEnd
    fullSuffix = appendTransitions life (appendTransitions singletonRoot (segmentSuffix segments))

    0 finish : macroNativeWord fullSuffix = [LBegin actor, LAdvance actor] ++ [OInsert root Root component] ++ macroNativeWord originalTail ->
      (out : SegmentedReplay name key world error value nameEq keyEq front
          [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail) **
        (r237ReplaySegments nameEq keyEq cut front [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail) = Just out,
         alignedReplayEnd (replayRight out) = segmentLifeEnd segments,
         alignedReplayEnd (replayLeft out) = segmentRootEnd segments,
         alignedReplayEnd (replaySuffix out) = reachedEnd)) ->
      (out : SegmentedReplay name key world error value nameEq keyEq front
          [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail) **
        (r237ReplaySegments nameEq keyEq cut front [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail) = Just out,
         the (end : SystemState name key value world error ** Transitions initial end) (reachedEnd ** reached) =
           (alignedReplayEnd (replaySuffix out) ** reachedTape out),
         alignedReplayEnd (replayRight out) = segmentLifeEnd segments,
         alignedReplayEnd (replayLeft out) = segmentRootEnd segments))
    finish wholeWord (out ** (computed, lifeCut, rootCut, _)) = (out ** (computed,
      r237SegmentedAssemblyIdentity nameEq keyEq front out fullSuffix (segmentAligned segments) wholeWord reached (segmentAssembly segments),
      lifeCut, rootCut))

    0 fromLicenses :
      (AlignedTransitions name key world error value nameEq keyEq life,
       AlignedTransitions name key world error value nameEq keyEq singletonRoot,
       AlignedTransitions name key world error value nameEq keyEq (segmentSuffix segments),
       macroNativeWord life = [LBegin actor, LAdvance actor],
       macroNativeWord singletonRoot = [OInsert root Root component],
       macroNativeWord fullSuffix = [LBegin actor, LAdvance actor] ++ [OInsert root Root component] ++ macroNativeWord originalTail) ->
      (out : SegmentedReplay name key world error value nameEq keyEq front
          [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail) **
        (r237ReplaySegments nameEq keyEq cut front [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail) = Just out,
         the (end : SystemState name key value world error ** Transitions initial end) (reachedEnd ** reached) =
           (alignedReplayEnd (replaySuffix out) ** reachedTape out),
         alignedReplayEnd (replayRight out) = segmentLifeEnd segments,
         alignedReplayEnd (replayLeft out) = segmentRootEnd segments))
    fromLicenses (lifeAligned, rootAligned, suffixAligned, lifeWord, rootWord, wholeWord) =
      finish wholeWord (r237SegmentsFromLocalReferences nameEq keyEq front
        [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord originalTail)
        life singletonRoot (segmentSuffix segments) lifeAligned rootAligned suffixAligned lifeWord rootWord (segmentSuffixRequests segments))
