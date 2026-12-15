module DGamma.L2R66RosterNameRead

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterHasName

%default total
%unbound_implicits off

||| Equality of Boolean observations, not equality of returned fibers.
export
0 rosterNameRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (wanted : name) ->
  (rows : List (Binding name (FiberAt name key value world error))) ->
  rosterHasName ne wanted (declarationRoster {name} {key} {world} {error} {value} rows) =
  isJust (lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted rows)
rosterNameRead ne wanted [] = Refl
rosterNameRead {name} {key} {world} {error} {value} ne wanted (Bind actor row :: rest) =
  observe (decEq @{ne} wanted actor) Refl
  where
    Item : Type
    Item = Binding name (FiberAt name key value world error)

    0 hit : (a, b : name) -> (same : a = b) -> (cell : FiberAt name key value world error b) ->
      (0 read : decEq @{ne} a b = Yes same) ->
      isJust (lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} a (Bind b cell :: rest)) = True
    hit a _ Refl cell read = rewrite read in Refl

    0 observe : (choice : Dec (wanted = actor)) -> (0 read : decEq @{ne} wanted actor = choice) ->
      rosterHasName ne wanted (declarationRoster {name} {key} {world} {error} {value} (the (List Item) (Bind actor row :: rest))) =
      isJust (lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted (Bind actor row :: rest))
    observe (Yes eq) read = trans (rewrite read in Refl) (sym (hit wanted actor eq row read))
    observe (No _) read = rewrite read in rosterNameRead ne wanted rest
