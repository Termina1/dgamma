module DGamma.L2R61ParentPublisherProbePair

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60PublisherStageRead
import DGamma.L2R61NativeStageCapture

%default total
%unbound_implicits off

||| Exact effects of the two Parent0 probes from their native captures,
||| together with the publisher inverse results on the reached probes.
public export
record ParentPublisherProbePair {first, last : SystemState Nat Bool (\_ => Unit) Unit String}
  (trace : Transitions first last) where
  constructor MkParentPublisherProbePair
  publisherFive : PublisherStageRead trace 5 False
  publisherFour : PublisherStageRead trace 4 True
  secondParent : IteratorStage Nat Bool Unit String (\_ => Unit) 0 trace
  finalParent : IteratorStage Nat Bool Unit String (\_ => Unit) 0 trace
  0 fiveAtSecond : (origin, probe : EffectState Nat Bool (\_ => Unit) Unit) ->
    (moved : EffectState Nat Bool (\_ => Unit) Unit **
      (runTraceEffectTransformation (TraceCompose
        (TraceGenerator (IteratorYieldedGenerator secondParent (nativeStageCapture secondParent)))
        (TraceGenerator (IteratorForwardGenerator secondParent))) origin = Just moved,
       PartialRelated (EffectState Nat Bool (\_ => Unit) Unit) (EffectStateRelated (snd fixtureDictionaries))
         (traceGeneratorMap (IteratorYieldedGenerator (publisherStage publisherFive) moved) probe)
         (traceGeneratorMap (IteratorYieldedGenerator (publisherStage publisherFive) origin) probe)))
  0 fourAtFinal : (origin, probe : EffectState Nat Bool (\_ => Unit) Unit) ->
    (moved : EffectState Nat Bool (\_ => Unit) Unit **
      (runTraceEffectTransformation (TraceCompose
        (TraceGenerator (IteratorYieldedGenerator finalParent (nativeStageCapture finalParent)))
        (TraceGenerator (IteratorForwardGenerator finalParent))) origin = Just moved,
       PartialRelated (EffectState Nat Bool (\_ => Unit) Unit) (EffectStateRelated (snd fixtureDictionaries))
         (traceGeneratorMap (IteratorYieldedGenerator (publisherStage publisherFour) moved) probe)
         (traceGeneratorMap (IteratorYieldedGenerator (publisherStage publisherFour) origin) probe)))
