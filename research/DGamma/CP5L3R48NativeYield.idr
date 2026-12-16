module DGamma.CP5L3R48NativeYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A successful physical yield: the exact Fired edge, exact source lookup
||| with the literal remaining program, actual evaluator observations, and
||| actual resulting actor row with the pushed primitive inverse.
public export
record L3R48NativeYield
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  {before, afterState : SystemState name key value world error}
  (edge : Transition before afterState)
  (component : Component key value world error)
  (view : View name (dependencies (componentDependencies component)))
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)))
  (accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) where
  constructor MkL3R48NativeYield
  nativeParent : Parent name
  nativeBit : Bool
  nativeTable : OwnedTable key value (componentProvisions component)
  nativeTag : RuleTag
  0 nativeChecked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (nativeTag, afterState)
  0 nativeEdgeExact : edge = Fired nameEq keyEq (LAdvance actor) nativeTag nativeChecked
  0 nativeSource : lookupFiber @{nameEq} actor (registry before) =
    Just (MkFiber component nativeParent nativeBit nativeTable (Reloading (step :: rest) accum view))
  nativeEvaluation : L3R48StageYield nameEq keyEq before component nativeTable view step
  0 nativeDestination : Either
    (rest = [], nativeTag = LFinishTag, lookupFiber @{nameEq} actor (registry afterState) =
      Just (MkFiber component nativeParent nativeBit (localTable (stageAfter nativeEvaluation))
        (Active (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse nativeEvaluation)) view)))
    (next : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component) **
     more : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
     (rest = next :: more, nativeTag = LIterTag, lookupFiber @{nameEq} actor (registry afterState) =
       Just (MkFiber component nativeParent nativeBit (localTable (stageAfter nativeEvaluation))
         (Reloading rest (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse nativeEvaluation)) view))))
