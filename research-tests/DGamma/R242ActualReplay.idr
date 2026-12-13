module DGamma.R242ActualReplay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R230SerialRootBegin
import DGamma.R237SegmentedReplay
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R242Segments
import DGamma.R242ActualSegments
import DGamma.R242SegmentedIdentity
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original R239 family with the actual R240 two-node derivation,
||| retain its physical geometry alongside the segmented interpreter's own
||| successful result, the two intermediate cuts and literal tape identity.
public export
0 r242ActualSegmentedReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component
      (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))) **
    out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
      [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) **
    (r237ReplaySegments nameEq keyEq (MkSystemState (sourceAmbient input) (sourceRegistry input)) (r239Front input)
       [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) = Just out,
     the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
       (replayedFinal (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))) **
        swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))) =
       (alignedReplayEnd (replaySuffix out) ** reachedTape out),
     alignedReplayEnd (replayRight out) = segmentLifeEnd segments,
     alignedReplayEnd (replayLeft out) = segmentRootEnd segments))
r242ActualSegmentedReplay {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty =
  expose (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)
  where
    0 expose : {reachedEnd : SystemState name key value world error} -> (reached : Transitions (sourceFirst input) reachedEnd) ->
      (parts : R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component reached) ->
      (segments : R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component reached **
        out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
          [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) **
        (r237ReplaySegments nameEq keyEq (MkSystemState (sourceAmbient input) (sourceRegistry input)) (r239Front input)
           [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) = Just out,
         the (end : SystemState name key value world error ** Transitions (sourceFirst input) end) (reachedEnd ** reached) =
           (alignedReplayEnd (replaySuffix out) ** reachedTape out),
         alignedReplayEnd (replayRight out) = segmentLifeEnd segments,
         alignedReplayEnd (replayLeft out) = segmentRootEnd segments))
    expose reached parts = (parts ** r242ReplayOnSegments nameEq keyEq (r239Front input) tail actor root component reached parts)
