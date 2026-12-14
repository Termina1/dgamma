module DGamma.L2R60ParentContinuationStages

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R60NoProvisionRead
import DGamma.L2R60RegisteredContinuationRead

%default total
%unbound_implicits off

||| Use the real first Parent0 advance (slot 3) and any reachable nonempty
||| suffix of its actual installed registration program. At all origins,
||| the callback and its yielded inverse clear the empty-provision row;
||| the returned continuation is exactly the selected suffix's literal tail.
export
0 parentContinuationStage :
  (step : StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil)) ->
  (rest : List (StepEffect Bool (\_ => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil))) ->
  (0 reaches : ReachableSuffix [registeredStep 0, registeredStep 1, registeredStep 2] (step :: rest)) ->
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 siblingPrefix **
    (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
      (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
        (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
        (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest)))
parentContinuationStage step rest reaches = (stage ** observe)
  where
    0 stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 siblingPrefix
    stage = StageFromAdvance {before = siblingState 3} {afterState = siblingState 4}
      (fst fixtureDictionaries) (snd fixtureDictionaries) 0 LIterTag Refl
      (OccursLater (OccursLater (OccursLater OccursHere))) (siblingFrame 0) Refl
      [registeredStep 0, registeredStep 1, registeredStep 2] id EmptyView Refl step rest reaches

    0 observe : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
      (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
        (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
        (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} rest))
    observe (MkEffectState () rows) =
      case registeredContinuationRead [0,1,2] step rest reaches of
        (tag ** later ** (isRegister, _)) => rewrite isRegister in rewrite noProvisionReadsEmpty
          (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (rows 0)) in Refl
