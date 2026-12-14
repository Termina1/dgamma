module DGamma.L2R61ParentFinalActualStage

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import Data.Nat
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R60NoProvisionRead

%default total
%unbound_implicits off

||| This descriptor comes from the actual checked Parent0 advance at
||| physical slot 7 and reads that slot's own installed continuation.
export
0 parentFinalActualStage :
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 siblingPrefix **
    (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
      (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
        (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
        (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} [])))
parentFinalActualStage = (stage ** observe)
  where
    0 stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 siblingPrefix
    stage = StageFromAdvance {before = siblingState 7} {afterState = siblingState 8}
      (fst fixtureDictionaries) (snd fixtureDictionaries) 0 LFinishTag Refl
      (OccursLater (OccursLater (OccursLater (OccursLater (OccursLater (OccursLater (OccursLater OccursHere))))))) (siblingFrame 2) Refl
      [registeredStep 2] (pushLocalUndo @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (pushLocalUndo @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) id id) id) EmptyView Refl (registeredStep 2) [] SuffixHere

    0 observe : (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin = Just
      (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
        (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
        (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} []))
    observe (MkEffectState () rows) = rewrite noProvisionReadsEmpty
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (rows 0)) in Refl
