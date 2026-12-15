module DGamma.L2R74FilteredSlotOrder

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import DGamma.Calculus
import DGamma.L2R5RootCatalog
import DGamma.L2R22GroupMeasure
import DGamma.L2R23GroupRanks

%default total
%unbound_implicits off

||| Filtering never merges native birth slots. A new lower floor is valid
||| if every kept row actually lies at or above that floor.
export
0 filteredSlotOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  {low : Nat} -> {rows : List (RootCatalogEntry name key world error value)} ->
  (test : RootCatalogEntry name key world error value -> Bool) -> (0 sorted : SlotOrder low rows) -> (floor : Nat) ->
  (0 accepted : (row : RootCatalogEntry name key world error value) -> (0 inRows : Elem row rows) ->
    (0 keeps : test row = True) -> LTE floor (catalogOrdinal row)) -> SlotOrder floor (filter test rows)
filteredSlotOrder test SlotEnd floor accepted = SlotEnd
filteredSlotOrder test (SlotBirth {entry} {later} _ rest) floor accepted =
  case the (bit : Bool ** test entry = bit) (test entry ** Refl) of
    (False ** guard) => replace {p = SlotOrder floor} (sym (filterObservedHead test entry later False guard))
      (filteredSlotOrder test rest floor (\e, present, picked => accepted e (There present) picked))
    (True ** guard) => replace {p = SlotOrder floor} (sym (filterObservedHead test entry later True guard))
      (SlotBirth (accepted entry Here guard) (filteredSlotOrder test rest (S (catalogOrdinal entry))
        (\e, present, _ => rankLowerBound rest present)))
