module DGamma.CP5L3R64OffProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On a physically uninstalled row the extra invariant is just literal
||| emptiness of this actor's retained selection, in either direction.
public export
0 l3r64OffProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (state : SystemState name key value world error) -> (letters : List (L3R61Forward whole)) ->
  (0 off : installedAt @{nameEq} actor state = False) ->
  (l3r64ProgramRow nameEq keyEq actor letters (lookupFiber @{nameEq} actor (registry state)) -> letters = [],
   letters = [] -> l3r64ProgramRow nameEq keyEq actor letters (lookupFiber @{nameEq} actor (registry state)))
l3r64OffProgram {name} {key} {world} {error} {value} nameEq keyEq actor {whole} state letters off =
  observed (lookupFiber @{nameEq} actor (registry state)) Refl
  where
    0 impossibleRow : (cell : Fiber name key value world error) ->
      (0 found : lookupFiber @{nameEq} actor (registry state) = Just cell) ->
      (0 installedCell : installed (fiberLifecycle cell) = True) -> Void
    impossibleRow cell found installedCell = absurd (trans (sym off)
      (trans (installedAtFound nameEq actor state cell found) installedCell))

    0 observed : (row : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber @{nameEq} actor (registry state) = row) ->
      (l3r64ProgramRow nameEq keyEq actor letters row -> letters = [],
       letters = [] -> l3r64ProgramRow nameEq keyEq actor letters row)
    observed Nothing _ = (id, id)
    observed (Just (MkFiber _ _ _ _ (Inactive _))) _ = (id, id)
    observed (Just (MkFiber c p b t (Reloading rest u v))) found =
      void (impossibleRow (MkFiber c p b t (Reloading rest u v)) found Refl)
    observed (Just (MkFiber c p b t (Active u v))) found =
      void (impossibleRow (MkFiber c p b t (Active u v)) found Refl)
    observed (Just (MkFiber c p b t (Unloading u v e))) found =
      void (impossibleRow (MkFiber c p b t (Unloading u v e)) found Refl)
