module DGamma.L2R60ParentStagesAfterStem

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Decidable
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R27Program
import DGamma.L2R34Native
import DGamma.L2R60ParentContinuationStages

%default total
%unbound_implicits off

||| Lift every genuine reachable Parent0 continuation onto a longer native
||| tape. The original slot and callback/yield stay fixed.
export
0 parentContinuationAfterStem : {0 end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (future : Transitions (siblingState 10) end) ->
  (step : StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil)) ->
  (rest : List (StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil))) ->
  (0 reaches : ReachableSuffix [registeredStep 0, registeredStep 1, registeredStep 2] (step :: rest)) ->
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 (appendTransitions siblingPrefix future) **
    (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
      (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
        (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
        (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest)))
parentContinuationAfterStem future step rest reaches =
  add (parentContinuationStage step rest reaches)
  where
    0 liftIn : {0 first, cut, last, before, after : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (past : Transitions first cut) -> (future : Transitions cut last) ->
      (edge : Transition before after) -> OccursIn edge past -> OccursIn edge (appendTransitions past future)
    liftIn NoTransitions _ _ missing = void (noOccurrenceInEmpty missing)
    liftIn (MoreTransitions _ _) _ _ OccursHere = OccursHere
    liftIn (MoreTransitions _ tail) future edge (OccursLater later) = OccursLater (liftIn tail future edge later)

    0 add : (old : IteratorStage Nat Bool Unit String (\_ => Unit) 0 siblingPrefix **
      (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome old origin = Just
        (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
          (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
          (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest))) ->
      (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 (appendTransitions siblingPrefix future) **
      (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
        (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
          (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
          (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest)))
    add (old ** equation) = (embedIteratorStageOccurrence (liftIn siblingPrefix future) old ** keep old equation)
      where
        0 keep : (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 siblingPrefix) ->
          ((origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
            (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
              (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
              (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest))) ->
          (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
          iteratorStageOutcome (embedIteratorStageOccurrence (liftIn siblingPrefix future) stage) origin = Just
            (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
              (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
              (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest))
        keep (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) exact origin = exact origin
