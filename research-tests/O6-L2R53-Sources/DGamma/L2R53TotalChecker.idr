module DGamma.L2R53TotalChecker

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| Missing or non-Active actor cells are vacuous. An Active cell is tested
||| against the table it really owns, using its own component's declarations.
public export
actorTableTotal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> Maybe (Fiber name key value world error) -> Bool
actorTableTotal ke Nothing = True
actorTableTotal ke (Just fiber) = if isActive (fiberLifecycle fiber)
  then all (\key => isJust (lookupBinding @{ke} key (ownedValues (fiberTable fiber))))
    (dependencies (componentProvisions (fiberComponent fiber)))
  else True

||| Check only the owner of the actual edge, at its own actual after-state.
public export
checkedActorTable : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {before, after : SystemState name key value world error} -> Transition before after -> Bool
checkedActorTable ne ke {after} edge = actorTableTotal ke
  (lookupFiber @{ne} (actionOwner (transitionAction edge)) (registry after))
