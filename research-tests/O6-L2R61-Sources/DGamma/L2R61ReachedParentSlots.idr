module DGamma.L2R61ReachedParentSlots

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program

%default total
%unbound_implicits off

||| Both later Parent0 stages on one exact trace. Their tails differ;
||| neither descriptor is a relabeling of the first advance.
public export
record ReachedParentSlots {first, last : SystemState Nat Bool (\_ => Unit) Unit String}
  (trace : Transitions first last) where
  constructor MkReachedParentSlots
  parentSecondStage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 trace
  parentFinalStage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 trace
  0 parentSecondReads : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome parentSecondStage origin = Just
    (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
      (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
      (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} [registeredStep 2]))
  0 parentFinalReads : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome parentFinalStage origin = Just
    (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
      (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
      (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} []))
