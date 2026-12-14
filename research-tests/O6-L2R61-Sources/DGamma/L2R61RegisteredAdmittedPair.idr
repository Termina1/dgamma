module DGamma.L2R61RegisteredAdmittedPair

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60RegisteredGeneratorMaps
import DGamma.L2R60AdmittedOwnerTransforms

%default total
%unbound_implicits off

||| Admit the native forward and inverse captured at a chosen origin of
||| an observed registration stage. Capture and application are distinct.
export
0 registeredAdmittedPair : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 trace) ->
  (rest : List (StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil))) ->
  (0 readStage : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
    (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
      (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
      (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest))) ->
  (capture : EffectState Nat Bool (\_ => Unit) Unit) ->
  AdmittedOwnerTransforms (TraceCompose
    (TraceGenerator (IteratorYieldedGenerator stage capture)) (TraceGenerator (IteratorForwardGenerator stage)))
registeredAdmittedPair stage rest readStage capture = case registeredGeneratorMaps stage rest readStage capture of
  (forward, inverse) => AdmitCompose (AdmitGenerator inverse) (AdmitGenerator forward)
