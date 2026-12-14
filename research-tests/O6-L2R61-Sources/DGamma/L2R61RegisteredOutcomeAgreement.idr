module DGamma.L2R61RegisteredOutcomeAgreement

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
import DGamma.L2R61ObservedYieldAgreement

%default total
%unbound_implicits off

||| Every two successful native observations of this installed register
||| step agree on the continuation and the inverse map. The two origins
||| need not agree at all; the stage's read proves empty provisions.
export
0 registeredOutcomeAgreement : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 trace) ->
  (rest : List (StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil))) ->
  (0 readStage : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
    (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
      (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
      (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest))) ->
  (moved, origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  IteratorOutcomeAgreement Nat Bool (\_ => Unit) Unit String (snd fixtureDictionaries)
    (iteratorStageOutcome stage moved) (iteratorStageOutcome stage origin)
registeredOutcomeAgreement stage rest readStage moved origin = observedYieldAgreement (snd fixtureDictionaries)
  (iteratorStageOutcome stage moved) (iteratorStageOutcome stage origin)
  (setEffectTable @{fst fixtureDictionaries} 0 emptyContext moved)
  (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
  undo undo cont cont (readStage moved) (readStage origin) Refl (effectPartialMapReflexive (snd fixtureDictionaries) undo)
  where
    undo : PartialEffectMap Nat Bool (\_ => Unit) Unit
    undo = yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id

    cont : IteratorContinuation Bool (\_ => Unit) Unit String
    cont = MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest
