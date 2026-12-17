module DGamma.CP5L3R42LifecycleRootFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R42RootCellFields
import DGamma.CP5L3R42RootProjection
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetiredFlagEvaluationSpike
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native lifecycle always keeps the acting cell's static fields. Runtime
||| state may change; only the real lookup, parent, component, and bit enter.
public export
0 l3r42LifecycleRootFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (action : Action name key value world error) ->
  isLifecycleAction action = True ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry afterState)) =
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry before))
l3r42LifecycleRootFrame {name} {key} {world} {error} {value} nameEq keyEq action life before afterState tag raw =
  observe (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry before)) Refl
  where
    0 observe : (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry before) = seen ->
      l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry afterState)) =
      l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry before))
    observe Nothing absent = case rawAbsentOwnerInsertion name key world error value nameEq keyEq action before afterState tag raw absent of
      (_ ** _ ** inserted) => case trans (sym life) (cong isLifecycleAction inserted) of Refl impossible
    observe (Just old) present = case rawLifecycleRetiredFlags name key world error value nameEq keyEq action life before afterState tag old present raw of
      (next ** (found, bit)) => trans (cong l3r42RootProjection found)
        (trans (cong2 (\(parent, component), flag => l3r42RootCellFields parent component flag)
          (rawImmutableMetadataUpdate name key world error value nameEq (\actor, fields =>
            actor = actionOwner action -> fields = (fiberParent old, fiberComponent old))
            (actionOwner action) (registry before) (registry afterState)
            (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action before afterState tag raw))
            (\_, absent, _, _ => void (nothingIsNotJust (trans (sym absent) present)))
            (\actor, cell, cellFound, same => cong (\fiber => (fiberParent fiber, fiberComponent fiber))
              (justInjective (trans (sym cellFound) (trans
                (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry before)) same) present))))
            (actionOwner action) next found Refl) bit)
          (cong l3r42RootProjection (sym present)))
