module DGamma.L2R82CatalogEligibilityByRank

import Data.List
import Data.List.Elem
import Data.Maybe
import DGamma.Metatheory
import Data.Nat
import DGamma.L2R5RootCatalog
import DGamma.L2R7Classifier
import DGamma.L2R23GroupRanks
import DGamma.L2R82CatalogReadMember

%default total
%unbound_implicits off

||| Native catalogs strictly increase in physical ordinal. Thus the real
||| ordinal eligibility guard for two observed rows depends only on their
||| ranks, even when the moved row's physical ordinal differs.
export
0 catalogEligibilityByRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {floor : Nat} -> {rows : List (RootCatalogEntry name key world error value)} ->
  SlotOrder floor rows -> (seedRank, queryRank : Nat) -> (seed, query : RootCatalogEntry name key world error value) ->
  (0 seedRead : head' (drop seedRank rows) = Just seed) -> (0 queryRead : head' (drop queryRank rows) = Just query) ->
  (catalogOrdinal seed <= catalogOrdinal query) = lte seedRank queryRank
catalogEligibilityByRank {name} {key} {world} {error} {value} ordered seedRank queryRank seed query seedRead queryRead =
  trans (leToLte (catalogOrdinal seed) (catalogOrdinal query)) (bySlot ordered seedRank queryRank seed query seedRead queryRead)
  where
    0 yes : (a, b : Nat) -> (0 lower : LTE a b) -> lte a b = True
    yes Z b lower = Refl
    yes (S a) (S b) (LTESucc lower) = yes a b lower

    0 no : (a, b : Nat) -> (0 higher : LT b a) -> lte a b = False
    no (S a) Z higher = Refl
    no (S a) (S b) (LTESucc higher) = no a b higher

    0 bySlot : {lo : Nat} -> {entries : List (RootCatalogEntry name key world error value)} ->
      (orderedEntries : SlotOrder lo entries) -> (slotA, slotB : Nat) -> (rowA, rowB : RootCatalogEntry name key world error value) ->
      (0 atA : head' (drop slotA entries) = Just rowA) -> (0 atB : head' (drop slotB entries) = Just rowB) ->
      lte (catalogOrdinal rowA) (catalogOrdinal rowB) = lte slotA slotB
    bySlot SlotEnd slotA slotB rowA rowB atA atB = absurd (catalogReadMember [] slotA rowA atA)
    bySlot (SlotBirth {entry} _ _) Z Z rowA rowB atA atB =
      replace {p = \item => lte (catalogOrdinal rowA) (catalogOrdinal item) = True}
        (justInjective (trans (sym atA) atB)) (yes (catalogOrdinal rowA) (catalogOrdinal rowA) reflexive)
    bySlot (SlotBirth {entry} {later} _ rest) Z (S slotB) rowA rowB atA atB =
      replace {p = \item => lte (catalogOrdinal item) (catalogOrdinal rowB) = True} (justInjective atA)
        (yes (catalogOrdinal entry) (catalogOrdinal rowB) (lteSuccLeft (rankLowerBound rest (catalogReadMember later slotB rowB atB))))
    bySlot (SlotBirth {entry} {later} _ rest) (S slotA) Z rowA rowB atA atB =
      replace {p = \item => lte (catalogOrdinal rowA) (catalogOrdinal item) = False} (justInjective atB)
        (no (catalogOrdinal rowA) (catalogOrdinal entry) (rankLowerBound rest (catalogReadMember later slotA rowA atA)))
    bySlot (SlotBirth _ rest) (S slotA) (S slotB) rowA rowB atA atB = bySlot rest slotA slotB rowA rowB atA atB
