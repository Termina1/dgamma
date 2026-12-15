module DGamma.L2R66RosterReplaceRead

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R66DeclarationRoster

%default total
%unbound_implicits off

||| Static replacement changes neither the position nor the declaration
||| of the replaced entry. Runtime payloads themselves are not compared.
export
0 rosterReplaceRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (wanted : name) -> (old, next : Fiber name key value world error) ->
  (rows : List (Binding name (FiberAt name key value world error))) ->
  (0 occupied : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted rows = Just old) ->
  (0 static : fiberComponent next = fiberComponent old) ->
  declarationRoster {name} {key} {world} {error} {value}
    (replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted next rows) =
  declarationRoster {name} {key} {world} {error} {value} rows
rosterReplaceRead ne wanted old next [] occupied static = Refl
rosterReplaceRead {name} {key} {world} {error} {value} ne wanted old next (Bind actor row :: rest) occupied static =
  observe wanted actor row (decEq @{ne} wanted actor) Refl occupied
  where
    Item : Type
    Item = Binding name (FiberAt name key value world error)

    Ro : List Item -> List (name, List key)
    Ro = declarationRoster {name} {key} {world} {error} {value}

    0 observe : (a, b : name) -> (cell : FiberAt name key value world error b) ->
      (choice : Dec (a = b)) -> (0 read : decEq @{ne} a b = choice) ->
      (0 found : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} a (Bind b cell :: rest) = Just old) ->
      Ro (replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} a next (Bind b cell :: rest)) =
      Ro (Bind b cell :: rest)
    observe a _ cell (Yes Refl) read found = rewrite read in
      cong (\comp => (a, dependencies (componentProvisions comp)) :: Ro rest)
        (trans static (cong fiberComponent (sym (justInjective (trans (sym observed) found)))))
      where
        0 observed : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} a (Bind a cell :: rest) = Just cell
        observed = rewrite read in Refl
    observe a b cell (No _) read found = rewrite read in
      cong ((b, dependencies (componentProvisions (fiberComponent cell))) ::)
        (rosterReplaceRead ne a old next rest (trans (sym observed) found) static)
      where
        0 observed : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} a (Bind b cell :: rest) = lookupEntries @{ne} a rest
        observed = rewrite read in Refl
