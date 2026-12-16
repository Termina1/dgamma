module DGamma.CP5L3R65ReadActiveRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R65ActiveRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the row whose actual lookup is tested by supportedActiveAt.
public export
0 l3r65ReadActiveRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (state : SystemState name key value world error) -> (actor : name) ->
  (0 active : supportedActiveAt @{nameEq} actor state = True) -> L3R65ActiveRow nameEq state actor
l3r65ReadActiveRow {name} {key} {world} {error} {value} nameEq state actor active =
  observe (lookupFiber @{nameEq} actor (registry state)) Refl
  where
    0 seeCell : (cell : Fiber name key value world error) ->
      lookupFiber @{nameEq} actor (registry state) = Just cell ->
      isActive (fiberLifecycle cell) = True -> L3R65ActiveRow nameEq state actor
    seeCell (MkFiber component parent bit table (Active undo view)) found _ =
      MkL3R65ActiveRow component parent bit table undo view found
    seeCell (MkFiber _ _ _ _ (Inactive _)) _ Refl impossible
    seeCell (MkFiber _ _ _ _ (Reloading _ _ _)) _ Refl impossible
    seeCell (MkFiber _ _ _ _ (Unloading _ _ _)) _ Refl impossible

    0 observe : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry state) = observed -> L3R65ActiveRow nameEq state actor
    observe Nothing found = void (uninhabited (trans (sym missing) active))
      where
        0 missing : supportedActiveAt @{nameEq} actor state = False
        missing = rewrite found in Refl
    observe (Just cell) found = seeCell cell found
      (trans (sym (l3r47ActiveAtLookup nameEq state actor cell found)) active)
