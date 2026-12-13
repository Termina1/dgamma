module DGamma.R242ReplayCapital

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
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
import DGamma.R242ActualReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Feed a real operational consumer: the original derivation, bundle,
||| external inputs and literal geometry are all indexed at the evaluator's
||| actual Just tape. There is no independently nominated replay output.
public export
0 r242ActualReplayCapital :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
      [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) **
    (r237ReplaySegments nameEq keyEq (MkSystemState (sourceAmbient input) (sourceRegistry input)) (r239Front input)
       [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) = Just out,
     FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) (reachedTape out),
     ReplayInvariantBundle name key world error value protocol nameEq keyEq (reachedTape out),
     SameExternalOrchestration nameEq (r240OriginalWithTail input tail) (reachedTape out),
     R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component (reachedTape out)))
r242ActualReplayCapital {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty =
  deliver (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (r240TwoFinite protocol nameEq keyEq owner actor root component input tail premises empty)
    (swappedPremises (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (r242ActualSegmentedReplay protocol nameEq keyEq owner actor root component input tail premises empty)
  where
    0 carry : (reference, computed : (end : SystemState name key value world error ** Transitions (sourceFirst input) end)) ->
      reference = computed ->
      (FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) (DPair.snd reference),
       ReplayInvariantBundle name key world error value protocol nameEq keyEq (DPair.snd reference),
       SameExternalOrchestration nameEq (r240OriginalWithTail input tail) (DPair.snd reference),
       R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component (DPair.snd reference)) ->
      (FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) (DPair.snd computed),
       ReplayInvariantBundle name key world error value protocol nameEq keyEq (DPair.snd computed),
       SameExternalOrchestration nameEq (r240OriginalWithTail input tail) (DPair.snd computed),
       R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component (DPair.snd computed))
    carry _ _ Refl capital = capital

    0 deliver : {reachedEnd : SystemState name key value world error} -> (reached : Transitions (sourceFirst input) reachedEnd) ->
      FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) reached ->
      ReplayInvariantBundle name key world error value protocol nameEq keyEq reached ->
      (segments : R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component reached **
        out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
          [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) **
        (r237ReplaySegments nameEq keyEq (MkSystemState (sourceAmbient input) (sourceRegistry input)) (r239Front input)
           [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) = Just out,
         the (end : SystemState name key value world error ** Transitions (sourceFirst input) end) (reachedEnd ** reached) =
           (alignedReplayEnd (replaySuffix out) ** reachedTape out),
         alignedReplayEnd (replayRight out) = segmentLifeEnd segments,
         alignedReplayEnd (replayLeft out) = segmentRootEnd segments)) ->
      (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
          [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) **
        (r237ReplaySegments nameEq keyEq (MkSystemState (sourceAmbient input) (sourceRegistry input)) (r239Front input)
           [LBegin actor, LAdvance actor] [OInsert root Root component] (macroNativeWord tail) = Just out,
         FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) (reachedTape out),
         ReplayInvariantBundle name key world error value protocol nameEq keyEq (reachedTape out),
         SameExternalOrchestration nameEq (r240OriginalWithTail input tail) (reachedTape out),
         R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component (reachedTape out)))
    deliver {reachedEnd} reached finite bundle (segments ** out ** (computed, identical, _, _)) =
      (out ** (computed, carry (reachedEnd ** reached) (alignedReplayEnd (replaySuffix out) ** reachedTape out) identical
        (finite, bundle, o19FiniteSameExternalInputs nameEq finite, segments)))
