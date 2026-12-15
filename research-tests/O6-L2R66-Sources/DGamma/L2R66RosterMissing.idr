module DGamma.L2R66RosterMissing

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterHasName
import DGamma.L2R66RosterNameRead

%default total
%unbound_implicits off

||| Use the observed Boolean to exclude a positive native lookup, on the
||| actual registry and without inspecting its uniqueness certificate.
export
0 rosterMissing : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (wanted : name) -> (cells : Registry name key value world error) ->
  (0 absent : rosterHasName ne wanted
    (declarationRoster {name} {key} {world} {error} {value} (bindings cells)) = False) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} wanted cells = Nothing
rosterMissing {name} {key} {world} {error} {value} ne wanted (MkCoeffectContext rows unique) absent =
  observe (lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted rows) Refl
  where
    0 observe : (seen : Maybe (FiberAt name key value world error wanted)) ->
      (0 read : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted rows = seen) ->
      lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} wanted rows = Nothing
    observe Nothing read = read
    observe (Just _) read =
      case trans (sym (trans (rosterNameRead ne wanted rows) (cong isJust read))) absent of
        Refl impossible
