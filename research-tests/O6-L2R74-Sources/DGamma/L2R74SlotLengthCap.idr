module DGamma.L2R74SlotLengthCap

import Data.List
import Data.List.Elem
import Data.Nat
import DGamma.Calculus
import DGamma.L2R5RootCatalog
import DGamma.L2R23GroupRanks

%default total
%unbound_implicits off

||| One slot per birth: a strictly ordered list between an inclusive
||| floor and an exclusive cap has room for its entire physical rank.
export
0 slotLengthCap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {floor : Nat} -> {rows : List (RootCatalogEntry name key world error value)} ->
  (0 sorted : SlotOrder floor rows) -> (cap : Nat) -> (0 room : LTE floor cap) ->
  (0 each : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e rows) -> LT (catalogOrdinal e) cap) ->
  LTE (floor + length rows) cap
slotLengthCap {floor} SlotEnd cap room each = replace {p = \low => LTE low cap} (sym (plusZeroRightNeutral floor)) room
slotLengthCap {floor} (SlotBirth {entry} {later} low rest) cap room each = transitive
  (plusLteMonotoneRight (S (length later)) floor (catalogOrdinal entry) low)
  (replace {p = \n => LTE n cap} (plusSuccRightSucc (catalogOrdinal entry) (length later))
    (slotLengthCap rest cap (each entry Here) (\e, present => each e (There present))))
