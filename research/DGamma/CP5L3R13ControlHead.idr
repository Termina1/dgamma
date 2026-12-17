module DGamma.CP5L3R13ControlHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a closing action on a current, non-root fiber contributes a row.
||| The row carries no transition, scan, or equality witness.
public export
l3r13ControlHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> Nat -> GenerationEnvironment name ->
  SystemState name key value world error -> Action name key value world error ->
  List (Nat, Bool, RegistrationGeneration name)
l3r13ControlHead {name} {key} {world} {error} {value} nameEq site live source action =
  case action of
    ORetire owner => atEdge False owner
    ORemove owner => atEdge True owner
    _ => []
  where
    atEdge : Bool -> name -> List (Nat, Bool, RegistrationGeneration name)
    atEdge removal owner =
      case lookupFiber {name} {key} {world} {error} {value} @{nameEq} owner (registry source) of
        Nothing => []
        Just fiber => case fiberParent fiber of
          Root => []
          ChildOf _ => case lookupCurrentGeneration @{nameEq} owner live of
            Nothing => []
            Just stamp => [(site, removal, stamp)]
