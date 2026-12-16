module DGamma.L2R61PublisherStabilityAtProbe

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R60ObservedIteratorMaps
import DGamma.L2R60PublisherOutcome
import DGamma.L2R60PublisherStageRead
import DGamma.L2R61ConsumeObservedAgreement

%default total
%unbound_implicits off

||| Use a produced stable outcome to compare the actual yielded-inverse
||| generators at a common probe. We transport their observed Maybe
||| results, not the underlying callback functions.
export
0 publisherStabilityAtProbe : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} -> {key : Bool} ->
  (reads : PublisherStageRead trace actor key) -> (moved, origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  (0 stable : IteratorOutcomeAgreement Nat Bool (\_ => Unit) Unit String (snd fixtureDictionaries)
    (iteratorStageOutcome (publisherStage reads) moved) (iteratorStageOutcome (publisherStage reads) origin)) ->
  (probe : EffectState Nat Bool (\_ => Unit) Unit) ->
  PartialRelated (EffectState Nat Bool (\_ => Unit) Unit) (EffectStateRelated (snd fixtureDictionaries))
    (traceGeneratorMap (IteratorYieldedGenerator (publisherStage reads) moved) probe)
    (traceGeneratorMap (IteratorYieldedGenerator (publisherStage reads) origin) probe)
publisherStabilityAtProbe {actor} {key} reads moved origin stable probe =
  replace {p = \x => PartialRelated (EffectState Nat Bool (\_ => Unit) Unit) (EffectStateRelated (snd fixtureDictionaries))
    x (traceGeneratorMap (IteratorYieldedGenerator (publisherStage reads) origin) probe)} (sym (at moved))
    (replace {p = \y => PartialRelated (EffectState Nat Bool (\_ => Unit) Unit) (EffectStateRelated (snd fixtureDictionaries))
      (undo moved probe) y} (sym (at origin))
      (snd (consumeObservedAgreement (snd fixtureDictionaries) (iteratorStageOutcome (publisherStage reads) moved)
        (iteratorStageOutcome (publisherStage reads) origin) (put moved) (put origin)
        (undo moved) (undo origin) cont cont (seen moved) (seen origin) stable probe)))
  where
    put : EffectState Nat Bool (\_ => Unit) Unit -> EffectState Nat Bool (\_ => Unit) Unit
    put state = setEffectTable @{fst fixtureDictionaries} actor (ownedValues (publisherTable key)) state

    undo : EffectState Nat Bool (\_ => Unit) Unit -> PartialEffectMap Nat Bool (\_ => Unit) Unit
    undo capture state = Just (setEffectTable @{fst fixtureDictionaries} actor
      (ownedValues (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec key) (effectTables capture actor)))
      (setEffectAmbient (effectAmbient state) state))

    cont : IteratorContinuation Bool (\_ => Unit) Unit String
    cont = MkIteratorContinuation {deps = []} {provision = publisherSpec key} []

    0 seen : (source : EffectState Nat Bool (\_ => Unit) Unit) ->
      iteratorStageOutcome (publisherStage reads) source = Just (IteratorYielded (put source) (undo source) cont)
    seen source = trans (publisherStageReads reads source) (publisherOutcomeOwnerRead actor key source)

    0 at : (source : EffectState Nat Bool (\_ => Unit) Unit) ->
      traceGeneratorMap (IteratorYieldedGenerator (publisherStage reads) source) probe = undo source probe
    at source = snd (observedIteratorMaps (publisherStage reads) source (put source) (undo source) cont (seen source)) probe
