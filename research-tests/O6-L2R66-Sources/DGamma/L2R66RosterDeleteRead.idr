module DGamma.L2R66RosterDeleteRead

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterErase

%default total
%unbound_implicits off

||| Native entry deletion induces the projected edit, in the same order.
||| No equality between source and successor registries is sought.
export
0 rosterDeleteRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (wanted : name) ->
  (rows : List (Binding name (FiberAt name key value world error))) ->
  declarationRoster {name} {key} {world} {error} {value}
    (deleteEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted rows) =
  rosterErase ne wanted (declarationRoster {name} {key} {world} {error} {value} rows)
rosterDeleteRead ne wanted [] = Refl
rosterDeleteRead {name} {key} {world} {error} {value} ne wanted (Bind actor row :: rest) =
  observe wanted actor row (decEq @{ne} wanted actor) Refl
  where
    Item : Type
    Item = Binding name (FiberAt name key value world error)

    0 observe : (a, b : name) -> (cell : FiberAt name key value world error b) ->
      (choice : Dec (a = b)) -> (0 read : decEq @{ne} a b = choice) ->
      declarationRoster {name} {key} {world} {error} {value}
        (deleteEntries {key = name} {value = FiberAt name key value world error} @{ne} a (the (List Item) (Bind b cell :: rest))) =
      rosterErase ne a (declarationRoster {name} {key} {world} {error} {value} (Bind b cell :: rest))
    observe a _ cell (Yes Refl) read = rewrite read in Refl
    observe a b cell (No _) read = rewrite read in
      cong ((b, dependencies (componentProvisions (fiberComponent cell))) ::) (rosterDeleteRead ne a rest)
