module DGamma.R258CutBarrierRefuses

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258CutBeforeLastCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Root input order and declaration conflicts are separate refusals.
||| A root control is a barrier only when its actual source row classifies
||| it as external; an external barrier is not bypassed by free provisions.
public export
0 r258CutBarrierRefuses :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (component : Component key value world error) ->
  {initial, first, last : SystemState name key value world error} ->
  (front : Transitions initial first) -> (edge : Transition first last) ->
  (trail : AvailabilityTrace name key world error value (appendTransitions front (MoreTransitions edge NoTransitions))) ->
  Either (rootInputAtSource name key world error value nameEq (transitionAction edge) first = True)
    (Either (rootDeclaredProvisionsFree name key world error value keyEq component first = False)
      (rootDeclaredProvisionsFree name key world error value keyEq component last = False)) ->
  rootCutCompatible name key world error value nameEq keyEq component (transitionCount front) trail = False
r258CutBarrierRefuses {name} {key} {world} {error} {value} nameEq keyEq component {first} {last} front edge trail refusal =
  trans (r258CutBeforeLastCell nameEq keyEq component front edge trail)
    (refused (rootDeclaredProvisionsFree name key world error value keyEq component first)
      (rootInputAtSource name key world error value nameEq (transitionAction edge) first)
      (rootDeclaredProvisionsFree name key world error value keyEq component last) refusal)
  where
    0 externalBarrier : (beforeFree, afterFree : Bool) -> (beforeFree && False && afterFree) = False
    externalBarrier False _ = Refl
    externalBarrier True _ = Refl

    0 targetConflict : (beforeFree, internal : Bool) -> (beforeFree && internal && False) = False
    targetConflict False _ = Refl
    targetConflict True False = Refl
    targetConflict True True = Refl

    0 refused : (early, external, late : Bool) ->
      Either (external = True) (Either (early = False) (late = False)) -> (early && not external && late) = False
    refused early external late (Left actualRoot) = rewrite actualRoot in externalBarrier early late
    refused early external late (Right (Left badSource)) = rewrite badSource in Refl
    refused early external late (Right (Right badTarget)) = rewrite badTarget in targetConflict early (not external)
