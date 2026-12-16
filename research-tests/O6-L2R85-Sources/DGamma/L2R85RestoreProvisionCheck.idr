module DGamma.L2R85RestoreProvisionCheck

import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Reinsert a deleted row into the provision scan only if that very row
||| is found and disjoint. The list is the actual pre-delete list.
export
0 restoreProvisionCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (provision : CoeffectSpec key) ->
  (row : Fiber name key value world error) -> (entries : List (Binding name (FiberAt name key value world error))) ->
  (0 found : lookupEntries @{ne} {value = FiberAt name key value world error} actor entries = Just row) ->
  (0 safe : not (provisionOverlap @{ke} provision (componentProvisions (fiberComponent row))) = True) ->
  (0 afterDelete : provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision
    (deleteEntries @{ne} actor entries) = True) ->
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision entries = True
restoreProvisionCheck ne ke actor provision row [] found safe afterDelete = case found of Refl impossible
restoreProvisionCheck {name} {key} {world} {error} {value} ne ke actor provision row (Bind current head :: tail) found safe afterDelete =
  observe (decEq @{ne} actor current) Refl
  where
    Entries : Type
    Entries = List (Binding name (FiberAt name key value world error))

    0 check : Entries -> Bool
    check = provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision

    0 observe : (seen : Dec (actor = current)) -> (0 read : decEq @{ne} actor current = seen) ->
      check (Bind current head :: tail) = True
    observe (Yes equal) read = rewrite headExact in rewrite safe in tailOK
      where
        0 headExact : head = row
        headExact = injective (trans (sym observedHead) found)
          where
            0 observedHead : lookupEntries @{ne} {value = FiberAt name key value world error}
              actor (Bind current head :: tail) = Just head
            observedHead = case equal of Refl => rewrite read in Refl

        0 tailOK : check tail = True
        tailOK = trans (sym (cong check observedDelete)) afterDelete
          where
            0 observedDelete : deleteEntries @{ne} actor (Bind current head :: tail) = tail
            observedDelete = case equal of Refl => rewrite read in Refl
    observe (No different) read = rewrite headOK in restoreProvisionCheck ne ke actor provision row tail tailFound safe tailOK
      where
        0 checkAfter : check (Bind current head :: deleteEntries @{ne} actor tail) = True
        checkAfter = trans (sym (cong check observedDelete)) afterDelete
          where
            0 observedDelete : deleteEntries @{ne} actor (Bind current head :: tail) = Bind current head :: deleteEntries @{ne} actor tail
            observedDelete = rewrite read in Refl

        0 headOK : not (provisionOverlap @{ke} provision (componentProvisions (fiberComponent head))) = True
        headOK = boolAndLeft _ _ checkAfter

        0 tailOK : check (deleteEntries @{ne} actor tail) = True
        tailOK = boolAndRight _ _ checkAfter

        0 tailFound : lookupEntries @{ne} {value = FiberAt name key value world error} actor tail = Just row
        tailFound = trans (sym observedTail) found
          where
            0 observedTail : lookupEntries @{ne} {value = FiberAt name key value world error} actor (Bind current head :: tail) =
              lookupEntries @{ne} {value = FiberAt name key value world error} actor tail
            observedTail = rewrite read in Refl
