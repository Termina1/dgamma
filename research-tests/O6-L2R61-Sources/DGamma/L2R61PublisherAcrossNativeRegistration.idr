module DGamma.L2R61PublisherAcrossNativeRegistration

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60PublisherStageRead
import DGamma.L2R61NativeStageCapture
import DGamma.L2R61RegisteredAdmittedPair
import DGamma.L2R61PublisherAfterAdmittedMove
import DGamma.L2R61PublisherStabilityAtProbe

%default total
%unbound_implicits off

||| Actually run a Parent0 forward/captured-inverse pair, using that
||| stage's own reached input as inverse origin. For a distinct publisher
||| consume stable outcomes at the reached move, then compare the real
||| yielded-inverse generators at an independent probe.
export
0 publisherAcrossNativeRegistration : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} -> {key : Bool} ->
  (reads : PublisherStageRead trace actor key) -> (0 apart : Not (actor = 0)) ->
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 trace) ->
  (rest : List (StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil))) ->
  (0 readStage : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
    (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
      (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
      (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest))) ->
  (origin, probe : EffectState Nat Bool (\_ => Unit) Unit) ->
  (moved : EffectState Nat Bool (\_ => Unit) Unit **
    (runTraceEffectTransformation (TraceCompose
      (TraceGenerator (IteratorYieldedGenerator stage (nativeStageCapture stage)))
      (TraceGenerator (IteratorForwardGenerator stage))) origin = Just moved,
     PartialRelated (EffectState Nat Bool (\_ => Unit) Unit) (EffectStateRelated (snd fixtureDictionaries))
       (traceGeneratorMap (IteratorYieldedGenerator (publisherStage reads) moved) probe)
       (traceGeneratorMap (IteratorYieldedGenerator (publisherStage reads) origin) probe)))
publisherAcrossNativeRegistration reads apart stage rest readStage origin probe =
  case publisherAfterAdmittedMove reads apart
    (TraceCompose (TraceGenerator (IteratorYieldedGenerator stage (nativeStageCapture stage)))
      (TraceGenerator (IteratorForwardGenerator stage)))
    (registeredAdmittedPair stage rest readStage (nativeStageCapture stage)) origin of
      (moved ** (ran, stable)) => (moved ** (ran, publisherStabilityAtProbe reads moved origin stable probe))
