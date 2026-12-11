module DGamma.L2R41RegistryHealth

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignTables
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate both executable folds at the original registry, from facts
||| about each binding lookup in that registry. Recursion changes only
||| the traversed list, never the registry against which views resolve.
export
0 closeRegistryHealth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (0 state : SystemState name key value world error) ->
  (0 each : (n : name) -> (fiber : Fiber name key value world error) ->
    (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} n (registry state) = Just fiber) ->
    (quietFiber {name} {key} {world} {error} {value} @{ne} @{ke} fiber (registry state) = True, fiberNotFailed {name} {key} {world} {error} {value} fiber = True)) ->
  (quiet {name} {key} {world} {error} {value} @{ne} @{ke} state = True, noFailedFibers {name} {key} {world} {error} {value} state = True)
closeRegistryHealth {name} {key} {world} {error} {value} ne ke state each =
  scan (bindings (registry state)) (\entry, present => present)
  where
    0 both : (l, r : Bool) -> (0 leftTrue : l = True) -> (0 rightTrue : r = True) -> l && r = True
    both _ _ Refl Refl = Refl
    0 scan : (entries : List (Binding name (FiberAt name key value world error))) ->
      (0 intoRegistry : (entry : Binding name (FiberAt name key value world error)) ->
        Elem entry entries -> Elem entry (bindings (registry state))) ->
      (allRecursive (quietEntryFor {name} {key} {world} {error} {value} @{ne} @{ke} (registry state)) entries = True,
       allList (notFailedEntry {name} {key} {world} {error} {value}) entries = True)
    scan [] _ = (Refl, Refl)
    scan (Bind n fiber :: rest) intoRegistry =
      case each n fiber (registryLookupFromMember {name} {key} {world} {error} {value} ne (registry state) (intoRegistry (Bind n fiber) Here)) of
        (headQuiet, headHealthy) =>
          case scan rest (\entry, present => intoRegistry entry (There present)) of
            (tailQuiet, tailHealthy) =>
              (both _ _ headQuiet tailQuiet, both _ _ headHealthy tailHealthy)
