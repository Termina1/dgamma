module DGamma.L2R33ActivationFixture

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import Data.List
import Data.Maybe
import Decidable.Equality

import Data.Fin

%default total
%unbound_implicits off

||| This is stronger than pointwise extensional agreement but only for the
||| two concrete operated pre-extension snapshots. Erased registry proofs
||| and the full SystemState are not equated.
export
0 originalToFalseSnapshot : runtimeSnapshot (registeredState 12) = runtimeSnapshot (controlScheduleState False 5)
originalToFalseSnapshot = Refl

||| Literal reached operations, not a default/evaluator-option state.
||| Both leaves retain their exact declarations, table and empty program.
public export
activationCut : Fin 5 -> SystemState Nat Bool (\key => Unit) Unit String
activationCut selected = cuts selected
  where
    begin4 : SystemState Nat Bool (\key => Unit) Unit String
    begin4 = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 4
      (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Reloading [] id EmptyView))
      (registry (registeredState 12)))
    finish4 : SystemState Nat Bool (\key => Unit) Unit String
    finish4 = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 4
      (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
      (registry (begin4)))
    begin5 : SystemState Nat Bool (\key => Unit) Unit String
    begin5 = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 5
      (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Reloading [] id EmptyView))
      (registry (finish4)))
    finish5 : SystemState Nat Bool (\key => Unit) Unit String
    finish5 = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 5
      (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView))
      (registry (begin5)))
    cuts : Fin 5 -> SystemState Nat Bool (\key => Unit) Unit String
    cuts 0 = registeredState 12
    cuts 1 = begin4
    cuts 2 = finish4
    cuts 3 = begin5
    cuts 4 = finish5

||| Real monitor success including the native empty-program Finish rule.
export
0 originalCheckedActivation :
  (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 4) (activationCut 0) = Just (LBeginTag, activationCut 1),
   checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4) (activationCut 1) = Just (LFinishTag, activationCut 2),
   checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 5) (activationCut 2) = Just (LBeginTag, activationCut 3),
   checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 5) (activationCut 3) = Just (LFinishTag, activationCut 4))
originalCheckedActivation = (Refl, Refl, Refl, Refl)
