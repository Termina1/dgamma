module DGamma.CP5L3R8YieldCursorReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R8FiberYieldCursor
import DGamma.CP5L3R8YieldCursorAt
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the actual pending head and suffix from certified yield provenance.
||| The supplied lookup can be the original source or a proved foreign frame.
export
0 l3r8YieldCursorReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {actor : name} -> {child : Component key value world error} ->
  {before, cut : SystemState name key value world error} ->
  (yielded : ParentRegistrationYield protocol nameEq actor child before) ->
  (0 actual : lookupFiber @{nameEq} actor (registry cut) = Just (parentFiberAtYield yielded)) ->
  l3r8YieldCursorAt nameEq actor cut = Just
    ( map registrationYieldTag (componentProgram (fiberComponent (parentFiberAtYield yielded))),
      Just (yieldTag yielded) :: map registrationYieldTag (sourceContinuation yielded))
l3r8YieldCursorReadback {name} {key} {world} {error} {value}
  {nameEq} {actor} {cut} yielded actual = rewrite actual in
    cursor (parentFiberAtYield yielded) (sourceStep yielded) (sourceContinuation yielded)
      (sourceAccumulator yielded) (sourceView yielded) (parentAtYield yielded) (yieldTag yielded) (stepYieldsTag yielded)
  where
    0 cursor : (fiber : Fiber name key value world error) ->
      (step : StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber)))
        (componentProvisions (fiberComponent fiber))) ->
      (tailSteps : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber)))
        (componentProvisions (fiberComponent fiber)))) ->
      (acc : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
        LocalState key value world (componentProvisions (fiberComponent fiber))) ->
      (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
      fiberLifecycle fiber = Reloading (step :: tailSteps) acc view ->
      (tag : Nat) -> registrationYieldTag step = Just tag ->
      l3r8FiberYieldCursor fiber = Just (map registrationYieldTag (componentProgram (fiberComponent fiber)),
        Just tag :: map registrationYieldTag tailSteps)
    cursor (MkFiber _ _ _ _ (Inactive _)) _ _ _ _ life _ _ = case life of Refl impossible
    cursor (MkFiber _ _ _ _ (Active _ _)) _ _ _ _ life _ _ = case life of Refl impossible
    cursor (MkFiber _ _ _ _ (Unloading _ _ _)) _ _ _ _ life _ _ = case life of Refl impossible
    cursor (MkFiber component _ _ _ (Reloading _ _ _)) step tailSteps _ _ life tag tagged =
      case life of Refl => rewrite tagged in Refl
