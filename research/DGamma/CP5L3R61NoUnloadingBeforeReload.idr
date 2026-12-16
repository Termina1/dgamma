module DGamma.CP5L3R61NoUnloadingBeforeReload

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48UnloadingPersists
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| An actual Reloading endpoint refutes Unloading at the start of every
||| installed suffix. Read the actual starting lookup to apply persistence.
public export
0 l3r61NoUnloadingBeforeReload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} ->
  InstalledTrace name key world error value nameEq keyEq actor tape ->
  reloadingAt @{nameEq} actor finalState = True -> unloadingEndpoint @{nameEq} actor first = True -> Void
l3r61NoUnloadingBeforeReload {name} {key} {world} {error} {value} nameEq keyEq actor installed
    endReloading startsUnloading =
  see (lookupFiber @{nameEq} actor (registry first)) Refl
  where
    0 see : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry first) = observed -> Void
    see Nothing exact = uninhabited (trans (sym (the (unloadingEndpoint @{nameEq} actor first = False) (rewrite exact in Refl))) startsUnloading)
    see (Just (MkFiber _ _ _ _ (Inactive _))) exact = uninhabited (trans (sym (the (unloadingEndpoint @{nameEq} actor first = False) (rewrite exact in Refl))) startsUnloading)
    see (Just (MkFiber _ _ _ _ (Reloading _ _ _))) exact = uninhabited (trans (sym (the (unloadingEndpoint @{nameEq} actor first = False) (rewrite exact in Refl))) startsUnloading)
    see (Just (MkFiber _ _ _ _ (Active _ _))) exact = uninhabited (trans (sym (the (unloadingEndpoint @{nameEq} actor first = False) (rewrite exact in Refl))) startsUnloading)
    see (Just (MkFiber origin owner flag owned (Unloading inverse committed outcome))) exact =
      cannotBeBoth (lookupFiber @{nameEq} actor (registry finalState)) Refl
        (l3r48UnloadingPersists nameEq keyEq actor installed origin owner flag owned inverse committed outcome exact)
      where
        0 cannotBeBoth : (seen : Maybe (Fiber name key value world error)) ->
          lookupFiber @{nameEq} actor (registry finalState) = seen -> unloadingEndpoint @{nameEq} actor finalState = True -> Void
        cannotBeBoth Nothing read evidence = uninhabited (trans (sym (the (unloadingEndpoint @{nameEq} actor finalState = False) (rewrite read in Refl))) evidence)
        cannotBeBoth (Just (MkFiber _ _ _ _ (Inactive _))) read evidence = uninhabited (trans (sym (the (unloadingEndpoint @{nameEq} actor finalState = False) (rewrite read in Refl))) evidence)
        cannotBeBoth (Just (MkFiber _ _ _ _ (Reloading _ _ _))) read evidence = uninhabited (trans (sym (the (unloadingEndpoint @{nameEq} actor finalState = False) (rewrite read in Refl))) evidence)
        cannotBeBoth (Just (MkFiber _ _ _ _ (Active _ _))) read evidence = uninhabited (trans (sym (the (unloadingEndpoint @{nameEq} actor finalState = False) (rewrite read in Refl))) evidence)
        cannotBeBoth (Just (MkFiber _ _ _ _ (Unloading _ _ _))) read _ = uninhabited
          (trans (sym (the (reloadingAt @{nameEq} actor finalState = False) (rewrite read in Refl))) endReloading)
