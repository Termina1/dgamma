module DGamma.L2R60PublishersCrossGenerators

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
import DGamma.L2R10OrdinalData
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60OwnerShapeCommute
import DGamma.L2R60PublisherGeneratorMaps

%default total
%unbound_implicits off

||| All four pairings of native publisher forward/captured-inverse
||| generators, at independent arbitrary inverse origins and arbitrary
||| application states. The stages are indexed by the same physical tape.
export
0 publishersCrossGenerators : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} ->
  (five : PublisherStageRead trace 5 False) -> (four : PublisherStageRead trace 4 True) ->
  (origin5, origin4 : EffectState Nat Bool (\_ => Unit) Unit) ->
  (PartialCommute (EffectStateEquivalence (snd fixtureDictionaries))
    (traceGeneratorMap (IteratorForwardGenerator (publisherStage five)))
    (traceGeneratorMap (IteratorForwardGenerator (publisherStage four))),
   PartialCommute (EffectStateEquivalence (snd fixtureDictionaries))
    (traceGeneratorMap (IteratorForwardGenerator (publisherStage five)))
    (traceGeneratorMap (IteratorYieldedGenerator (publisherStage four) origin4)),
   PartialCommute (EffectStateEquivalence (snd fixtureDictionaries))
    (traceGeneratorMap (IteratorYieldedGenerator (publisherStage five) origin5))
    (traceGeneratorMap (IteratorForwardGenerator (publisherStage four))),
   PartialCommute (EffectStateEquivalence (snd fixtureDictionaries))
    (traceGeneratorMap (IteratorYieldedGenerator (publisherStage five) origin5))
    (traceGeneratorMap (IteratorYieldedGenerator (publisherStage four) origin4)))
publishersCrossGenerators five four origin5 origin4 = case publisherGeneratorMaps five origin5 of
  (forward5, inverse5) => case publisherGeneratorMaps four origin4 of
    (forward4, inverse4) => (commute forward5 forward4, commute forward5 inverse4, commute inverse5 forward4, commute inverse5 inverse4)
  where
    0 apart : Not (the Nat 5 = 4)
    apart Refl impossible

    0 commute : {lmap, rmap : PartialEffectMap Nat Bool (\_ => Unit) Unit} ->
      OwnerEffectShape 5 lmap -> OwnerEffectShape 4 rmap -> PartialCommute (EffectStateEquivalence (snd fixtureDictionaries)) lmap rmap
    commute {lmap} {rmap} = ownerShapesCommute 5 4 apart lmap rmap
