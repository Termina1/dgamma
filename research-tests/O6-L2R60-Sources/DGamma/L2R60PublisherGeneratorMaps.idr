module DGamma.L2R60PublisherGeneratorMaps

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R60PublisherOutcome
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60ObservedIteratorMaps

%default total
%unbound_implicits off

||| Classify the two actual Equation-54 generator forms of a selected
||| publisher, including every captured inverse origin and probe state.
export
0 publisherGeneratorMaps : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} -> {key : Bool} ->
  (reads : PublisherStageRead trace actor key) -> (capture : EffectState Nat Bool (\_ => Unit) Unit) ->
  (OwnerEffectShape actor (traceGeneratorMap (IteratorForwardGenerator (publisherStage reads))),
   OwnerEffectShape actor (traceGeneratorMap (IteratorYieldedGenerator (publisherStage reads) capture)))
publisherGeneratorMaps {actor} {key} reads capture = (OverwritesEffect (ownedValues (publisherTable key)) forward,
  OverwritesEffect (ownedValues (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec key)
    (effectTables capture actor))) inverse)
  where
    0 sets : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> (next : EffectState Nat Bool (\_ => Unit) Unit **
      undo : PartialEffectMap Nat Bool (\_ => Unit) Unit ** continuation : IteratorContinuation Bool (\_ => Unit) Unit String **
      iteratorStageOutcome (publisherStage reads) origin = Just (IteratorYielded next undo continuation))
    sets origin = (setEffectTable @{fst fixtureDictionaries} actor (ownedValues (publisherTable key)) origin **
      (\probe => Just (setEffectTable @{fst fixtureDictionaries} actor
        (ownedValues (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec key) (effectTables origin actor)))
        (setEffectAmbient (effectAmbient probe) probe))) **
      MkIteratorContinuation {deps = []} {provision = publisherSpec key} [] **
      trans (publisherStageReads reads origin) (publisherOutcomeOwnerRead actor key origin))

    0 forward : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      traceGeneratorMap (IteratorForwardGenerator (publisherStage reads)) state =
        Just (setEffectTable @{fst fixtureDictionaries} actor (ownedValues (publisherTable key)) state)
    forward state = fst (observedIteratorMaps (publisherStage reads) state (DPair.fst (sets state))
      (DPair.fst (DPair.snd (sets state))) (DPair.fst (DPair.snd (DPair.snd (sets state))))
      (DPair.snd (DPair.snd (DPair.snd (sets state)))))

    0 inverse : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      traceGeneratorMap (IteratorYieldedGenerator (publisherStage reads) capture) state =
        Just (setEffectTable @{fst fixtureDictionaries} actor
          (ownedValues (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec key) (effectTables capture actor))) state)
    inverse (MkEffectState () rows) = snd (observedIteratorMaps (publisherStage reads) capture (DPair.fst (sets capture))
      (DPair.fst (DPair.snd (sets capture))) (DPair.fst (DPair.snd (DPair.snd (sets capture))))
      (DPair.snd (DPair.snd (DPair.snd (sets capture))))) (MkEffectState () rows)
