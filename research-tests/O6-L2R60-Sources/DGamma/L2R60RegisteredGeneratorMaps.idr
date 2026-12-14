module DGamma.L2R60RegisteredGeneratorMaps

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60NoProvisionRead
import DGamma.L2R60ObservedIteratorMaps

%default total
%unbound_implicits off

||| Apply the owner/continuation read of an actual Parent0 stage to both
||| generated maps. Its empty-provision inverse stays total at every probe,
||| including origins with unrelated payloads in the owner's table.
export
0 registeredGeneratorMaps : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 trace) ->
  (rest : List (StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil))) ->
  (0 reads : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
    (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
      (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
      (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest))) ->
  (capture : EffectState Nat Bool (\_ => Unit) Unit) ->
  (OwnerEffectShape 0 (traceGeneratorMap (IteratorForwardGenerator stage)),
   OwnerEffectShape 0 (traceGeneratorMap (IteratorYieldedGenerator stage capture)))
registeredGeneratorMaps stage rest reads capture = (OverwritesEffect emptyContext forward, OverwritesEffect emptyContext inverse)
  where
    inverseMap : PartialEffectMap Nat Bool (\_ => Unit) Unit
    inverseMap = yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id

    cont : IteratorContinuation Bool (\_ => Unit) Unit String
    cont = MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest

    0 forward : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      traceGeneratorMap (IteratorForwardGenerator stage) state = Just (setEffectTable @{fst fixtureDictionaries} 0 emptyContext state)
    forward state = fst (observedIteratorMaps stage state (setEffectTable @{fst fixtureDictionaries} 0 emptyContext state)
      inverseMap cont (reads state))

    0 inverse : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      traceGeneratorMap (IteratorYieldedGenerator stage capture) state = Just (setEffectTable @{fst fixtureDictionaries} 0 emptyContext state)
    inverse (MkEffectState () rows) = trans (snd (observedIteratorMaps stage capture
      (setEffectTable @{fst fixtureDictionaries} 0 emptyContext capture) inverseMap cont (reads capture)) (MkEffectState () rows))
      (rewrite noProvisionReadsEmpty (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (rows 0)) in Refl)
