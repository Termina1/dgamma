module DGamma.L2R86ReplaceKeepsProvisionScan

import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Replacing a found row without changing its declaration preserves the
||| provision guard. The lookup and replacement observe the same decision.
export
0 replaceKeepsProvisionScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (provision : CoeffectSpec key) ->
  (old, new : Fiber name key value world error) ->
  (rows : List (Binding name (FiberAt name key value world error))) ->
  (0 found : lookupEntries @{ne} {value = FiberAt name key value world error} actor rows = Just old) ->
  (0 declaration : componentProvisions (fiberComponent old) = componentProvisions (fiberComponent new)) ->
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision (replaceEntries @{ne} actor new rows) =
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision rows
replaceKeepsProvisionScan ne ke actor provision old new [] found declaration = case found of Refl impossible
replaceKeepsProvisionScan {name} {key} {world} {error} {value} ne ke actor provision old new (Bind current head :: tail) found declaration =
  observe (decEq @{ne} actor current) Refl
  where
    0 scan : List (Binding name (FiberAt name key value world error)) -> Bool
    scan = provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision

    0 observe : (seen : Dec (actor = current)) -> (0 read : decEq @{ne} actor current = seen) ->
      scan (replaceEntries @{ne} actor new (Bind current head :: tail)) = scan (Bind current head :: tail)
    observe (Yes equal) read = rewrite headExact in trans (cong scan observedReplace)
      (cong (\spec => not (provisionOverlap @{ke} provision spec) && scan tail) (sym declaration))
      where
        0 observedHead : lookupEntries @{ne} {value = FiberAt name key value world error} actor (Bind current head :: tail) = Just head
        observedHead = case equal of Refl => rewrite read in Refl

        0 headExact : head = old
        headExact = injective (trans (sym observedHead) found)

        0 observedReplace : replaceEntries @{ne} actor new (Bind current old :: tail) = Bind current new :: tail
        observedReplace = case equal of Refl => rewrite read in Refl
    observe (No _) read = rewrite read in cong (\ok => not (provisionOverlap @{ke} provision (componentProvisions (fiberComponent head))) && ok)
      (replaceKeepsProvisionScan ne ke actor provision old new tail (trans (sym observedTail) found) declaration)
      where
        0 observedTail : lookupEntries @{ne} {value = FiberAt name key value world error} actor (Bind current head :: tail) =
          lookupEntries @{ne} {value = FiberAt name key value world error} actor tail
        observedTail = rewrite read in Refl
