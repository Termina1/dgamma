module DGamma.CP5L3R48OpeningSeed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4ProgressProgramBound
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked Begin's own origin, real target view, and literal
||| destination row: the full component program and identity accumulator.
public export
0 l3r48OpeningSeed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, opened : SystemState name key value world error) ->
  BeginStep nameEq keyEq actor before opened ->
  (component : Component key value world error ** parent : Parent name **
    table : OwnedTable key value (componentProvisions component) **
    view : View name (dependencies (componentDependencies component)) **
    ( lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent False table (Inactive Nothing)),
      targetFiber @{nameEq} @{keyEq} (MkFiber component parent False table (Inactive Nothing)) (registry before) = Just view,
      lookupFiber @{nameEq} actor (registry opened) =
        Just (MkFiber component parent False table (Reloading (componentProgram component) id view)) ))
l3r48OpeningSeed {name} {key} {world} {error} {value} nameEq keyEq actor
    (MkSystemState ambient source) opened opening =
  case lifecycleActorPresent nameEq keyEq (LBegin actor) (MkSystemState ambient source) opened LBeginTag
    (checkedActionProjects nameEq keyEq (LBegin actor) (MkSystemState ambient source) opened LBeginTag (beginEquation opening)) Refl of
    (owner ** found) => case foreignBeginPlanView nameEq keyEq actor ambient source owner found LBeginTag opened
      (checkedActionProjects nameEq keyEq (LBegin actor) (MkSystemState ambient source) opened LBeginTag (beginEquation opening)) of
      MkForeignBeginPlanView {component} {parent} {table} view ownerShape targetFound _ afterShape =>
        (component ** parent ** table ** view **
          (trans found (cong Just ownerShape), targetFound,
           trans (sym (cong (\state => lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state)) afterShape))
             (lookupReplacedFiber @{nameEq} actor owner
               (MkFiber component parent False table (Reloading (componentProgram component) id view)) source found)))
