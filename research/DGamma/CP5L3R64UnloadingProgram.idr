module DGamma.CP5L3R64UnloadingProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a readback of a real Unloading row permits the weak branch.
public export
0 l3r64UnloadingProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (state : SystemState name key value world error) -> {letters : List (L3R61Forward whole)} ->
  (0 unloading : unloadingEndpoint @{nameEq} actor state = True) ->
  l3r64ProgramRow nameEq keyEq actor letters (lookupFiber @{nameEq} actor (registry state))
l3r64UnloadingProgram {name} {key} {world} {error} {value} nameEq keyEq actor {whole} state {letters} unloading =
  observed (lookupFiber @{nameEq} actor (registry state)) Refl
  where
    0 reject : (0 cold : unloadingEndpoint @{nameEq} actor state = False) -> Void
    reject cold = absurd (trans (sym cold) unloading)

    0 observed : (row : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber @{nameEq} actor (registry state) = row) ->
      l3r64ProgramRow nameEq keyEq actor letters row
    observed Nothing found = void (reject (rewrite found in Refl))
    observed (Just (MkFiber _ _ _ _ (Inactive _))) found = void (reject (rewrite found in Refl))
    observed (Just (MkFiber _ _ _ _ (Reloading _ _ _))) found = void (reject (rewrite found in Refl))
    observed (Just (MkFiber _ _ _ _ (Active _ _))) found = void (reject (rewrite found in Refl))
    observed (Just (MkFiber _ _ _ _ (Unloading _ _ _))) _ = ()
