module DGamma.CP5L3R48LastActiveOpening

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original aligned tape, find the actual last Begin of the
||| literally looked-up Active row, with installation at every suffix cut.
public export
0 l3r48LastActiveOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  bindings (registry initial) = [] ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry finalState) = Just cell ->
  isActive (fiberLifecycle cell) = True ->
  LastOpeningResult name key world error value nameEq keyEq actor tape
l3r48LastActiveOpening nameEq keyEq actor tape aligned empty
    cell@(MkFiber _ _ _ _ (Active _ _)) found _ =
  extractLastOpening nameEq keyEq actor tape aligned
    (emptyRegistryUninstalled nameEq actor initial empty)
    (trans (installedAtFound nameEq actor finalState cell found) Refl)
l3r48LastActiveOpening _ _ _ _ _ _ (MkFiber _ _ _ _ (Inactive _)) _ active = void (uninhabited active)
l3r48LastActiveOpening _ _ _ _ _ _ (MkFiber _ _ _ _ (Reloading _ _ _)) _ active = void (uninhabited active)
l3r48LastActiveOpening _ _ _ _ _ _ (MkFiber _ _ _ _ (Unloading _ _ _)) _ active = void (uninhabited active)
