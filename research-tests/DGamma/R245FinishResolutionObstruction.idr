module DGamma.R245FinishResolutionObstruction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SourceShapeSpike
import DGamma.R245OwnedDeclarationBefore
import DGamma.R245OwnedKeyInResolution
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| If a view genuinely resolves through the finishing owner, the earlier
||| view cannot resolve. Before Finish the owner is Reloading, and production
||| WF forbids another installed row from declaring the same requested key.
public export
0 r245FinishResolutionObstruction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  (before, cut : SystemState name key value world error) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance owner) before = Just (LFinishTag, cut)) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} before = True ->
  (deps : List key) -> (later : View name deps) ->
  resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    deps (registry cut) = Just later -> viewContains @{nameEq} owner later = True ->
  resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps (registry before) = Nothing
r245FinishResolutionObstruction {name} {key} {world} {error} {value}
  nameEq keyEq owner before cut checked valid deps later resolved contains =
  invert (advanceStructureTheorem nameEq keyEq owner before cut LFinishTag
    (checkedActionProjects nameEq keyEq (LAdvance owner) before cut LFinishTag checked))
  where
    0 invert : AdvanceStructure name key world error value nameEq keyEq owner LFinishTag before cut ->
      resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps (registry before) = Nothing
    invert (FinishAdvance fiber found (_ ** (_ ** (_ ** (life, _)))) _) =
      observe (resolveView @{nameEq} @{keyEq} deps (registry before)) Refl
        (r245OwnedKeyInResolution nameEq keyEq deps (registry cut) owner later resolved contains)
      where
        0 observe : (view : Maybe (View name deps)) ->
          resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps (registry before) = view ->
          (wanted : key ** (Elem wanted deps, providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
            wanted (registry cut) = Just owner)) ->
          resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps (registry before) = Nothing
        observe Nothing exact requested = exact
        observe (Just view) exact (wanted ** (inside, selected)) = void
          (o19ResolvedDependenciesExcluded nameEq keyEq before owner fiber found
            (rewrite life in Refl) valid deps view exact wanted inside
            (r245OwnedDeclarationBefore nameEq keyEq owner wanted (registry before) (registry cut)
              (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq (LAdvance owner) before cut LFinishTag
                (checkedActionProjects nameEq keyEq (LAdvance owner) before cut LFinishTag checked))) fiber found selected))
