module DGamma.L2R92DeleteKeepsProvisionScan

import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Deleting a found row whose declaration passes the scan preserves the
||| whole Boolean, even if some other row blocks the queried declaration.
export
0 deleteKeepsProvisionScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (provision : CoeffectSpec key) ->
  (row : Fiber name key value world error) -> (rows : List (Binding name (FiberAt name key value world error))) ->
  (0 found : lookupEntries @{ne} {value = FiberAt name key value world error} actor rows = Just row) ->
  (0 safe : not (provisionOverlap @{ke} provision (componentProvisions (fiberComponent row))) = True) ->
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision (deleteEntries @{ne} actor rows) =
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision rows
deleteKeepsProvisionScan ne ke actor provision row [] found safe = case found of Refl impossible
deleteKeepsProvisionScan {name} {key} {world} {error} {value} ne ke actor provision row (Bind current head :: tail) found safe =
  observe (decEq @{ne} actor current) Refl
  where
    0 scan : List (Binding name (FiberAt name key value world error)) -> Bool
    scan = provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision

    0 observe : (seen : Dec (actor = current)) -> (0 read : decEq @{ne} actor current = seen) ->
      scan (deleteEntries @{ne} actor (Bind current head :: tail)) = scan (Bind current head :: tail)
    observe (Yes equal) read = trans (cong scan observedDelete)
      (sym (trans (cong (\r => not (provisionOverlap @{ke} provision (componentProvisions (fiberComponent r))) && scan tail) headExact)
        (cong (\ok => ok && scan tail) safe)))
      where
        0 observedDelete : deleteEntries @{ne} actor (Bind current head :: tail) = tail
        observedDelete = case equal of Refl => rewrite read in Refl

        0 observedHead : lookupEntries @{ne} {value = FiberAt name key value world error}
          actor (Bind current head :: tail) = Just head
        observedHead = case equal of Refl => rewrite read in Refl

        0 headExact : head = row
        headExact = injective (trans (sym observedHead) found)
    observe (No _) read = rewrite read in
      cong (\ok => not (provisionOverlap @{ke} provision (componentProvisions (fiberComponent head))) && ok)
        (deleteKeepsProvisionScan ne ke actor provision row tail (trans (sym observedTail) found) safe)
      where
        0 observedTail : lookupEntries @{ne} {value = FiberAt name key value world error} actor (Bind current head :: tail) =
          lookupEntries @{ne} {value = FiberAt name key value world error} actor tail
        observedTail = rewrite read in Refl
