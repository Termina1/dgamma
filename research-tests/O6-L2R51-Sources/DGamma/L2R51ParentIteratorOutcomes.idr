module DGamma.L2R51ParentIteratorOutcomes

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.Bool
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native

%default total
%unbound_implicits off

||| Actual Parent0 iterator occurrences at cut3 and cut5, including
||| the exact intermediate lifecycle and the selected first reachable
||| suffix. Their evaluator yields the corresponding explicit continuation.
export
0 siblingActualIteratorYields :
  ((first : IteratorStage Nat Bool Unit String (\key => Unit) 0 siblingPrefix **
    (state : EffectState Nat Bool (\key => Unit) Unit) -> iteratorStageOutcome first state = Just
      (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0
          (ownedValues (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (effectTables state 0)))
          (setEffectAmbient (effectAmbient state) state))
        (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
        (MkIteratorContinuation [registeredStep 1, registeredStep 2]))),
   (second : IteratorStage Nat Bool Unit String (\key => Unit) 0 siblingPrefix **
    (state : EffectState Nat Bool (\key => Unit) Unit) -> iteratorStageOutcome second state = Just
      (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0
          (ownedValues (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (effectTables state 0)))
          (setEffectAmbient (effectAmbient state) state))
        (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
        (MkIteratorContinuation [registeredStep 2]))))
siblingActualIteratorYields = ((at3 ** \state => Refl), (at5 ** \state => Refl))
  where
    0 at3 : IteratorStage Nat Bool Unit String (\key => Unit) 0 siblingPrefix
    at3 = StageFromAdvance {before = siblingState 3} {afterState = siblingState 4}
      (fst fixtureDictionaries) (snd fixtureDictionaries) 0 LIterTag Refl
      (OccursLater (OccursLater (OccursLater OccursHere))) (siblingFrame 0) Refl
      [registeredStep 0, registeredStep 1, registeredStep 2] id EmptyView Refl
      (registeredStep 0) [registeredStep 1, registeredStep 2] SuffixHere
    0 at5 : IteratorStage Nat Bool Unit String (\key => Unit) 0 siblingPrefix
    at5 = StageFromAdvance {before = siblingState 5} {afterState = siblingState 6}
      (fst fixtureDictionaries) (snd fixtureDictionaries) 0 LIterTag Refl
      (OccursLater (OccursLater (OccursLater (OccursLater (OccursLater OccursHere))))) (siblingFrame 1) Refl
      [registeredStep 1, registeredStep 2]
      (pushLocalUndo @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) id id) EmptyView Refl
      (registeredStep 1) [registeredStep 2] SuffixHere
