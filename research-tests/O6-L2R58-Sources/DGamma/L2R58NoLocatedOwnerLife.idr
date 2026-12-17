module DGamma.L2R58NoLocatedOwnerLife

import Data.List
import Data.List.Quantifiers
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R33LocatedPrefix

%default total
%unbound_implicits off

||| Read no-earlier lifecycle evidence at a genuine located action, not
||| by a guessed number or by dropping the owner test.
export
0 noLocatedOwnerLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, end : SystemState name key value world error} ->
  {0 tape : Transitions first end} -> {0 actor : name} ->
  {0 action : Action name key value world error} ->
  (0 absent : NoLifecycleBy actor tape) -> (occ : LocatedActionOccurrence action tape) ->
  (0 lifecycle : isLifecycleAction action = True) -> (0 owner : actionOwner action = actor) -> Void
noLocatedOwnerLife {name} {key} {world} {error} {value} {actor} absent occ lifecycle owner =
  locatedSatisfiesWord (\act => isLifecycleAction act = True -> Not (actionOwner act = actor))
    (wordNever absent) occ lifecycle owner
  where
    0 owners : {0 before, after : SystemState name key value world error} ->
      (step : Transition before after) -> transitionActor step = actionOwner (transitionAction step)
    owners (Fired _ _ (OInsert _ _ _) _ _) = Refl
    owners (Fired _ _ (ORetire _) _ _) = Refl
    owners (Fired _ _ (ORemove _) _ _) = Refl
    owners (Fired _ _ (LBegin _) _ _) = Refl
    owners (Fired _ _ (LAdvance _) _ _) = Refl
    owners (Fired _ _ (LDivert _) _ _) = Refl
    owners (Fired _ _ (LLeave _) _ _) = Refl
    owners (Fired _ _ (LUnload _) _ _) = Refl

    0 wordNever : {0 start, finish : SystemState name key value world error} ->
      {0 trace : Transitions start finish} -> NoLifecycleBy actor trace ->
      All (\act => isLifecycleAction act = True -> Not (actionOwner act = actor)) (chainWord trace)
    wordNever NoLifecycleByEnd = []
    wordNever (NoLifecycleByStep (Fired ne ke actual tag valid) rest exclude later) =
      (\live, who => exclude live (trans (owners (Fired ne ke actual tag valid)) who)) :: wordNever later
