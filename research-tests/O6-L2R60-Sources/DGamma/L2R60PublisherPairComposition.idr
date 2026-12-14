module DGamma.L2R60PublisherPairComposition

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
import DGamma.L2R10OrdinalData
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60AdmittedOwnerTransforms
import DGamma.L2R60AdmittedPublisherForwardInverse
import DGamma.L2R60AdmittedTransformsCommute

%default total
%unbound_implicits off

||| On the very same tape, take both native publishers' forward/inverse
||| pairs, with independent captured origins. The actual two-generator
||| compositions commute at all probes; no Equation-55 claim is made.
export
0 publisherPairComposition : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} ->
  (five : PublisherStageRead trace 5 False) -> (four : PublisherStageRead trace 4 True) ->
  (capture5, capture4 : EffectState Nat Bool (\_ => Unit) Unit) ->
  PartialCommute (EffectStateEquivalence (snd fixtureDictionaries))
    (runTraceEffectTransformation (TraceCompose
      (TraceGenerator (IteratorYieldedGenerator (publisherStage five) capture5))
      (TraceGenerator (IteratorForwardGenerator (publisherStage five)))))
    (runTraceEffectTransformation (TraceCompose
      (TraceGenerator (IteratorYieldedGenerator (publisherStage four) capture4))
      (TraceGenerator (IteratorForwardGenerator (publisherStage four)))))
publisherPairComposition five four capture5 capture4 =
  admittedTransformsCommute apart (admittedPublisherForwardInverse five capture5) (admittedPublisherForwardInverse four capture4)
  where
    0 apart : Not (the Nat 5 = 4)
    apart Refl impossible
