module DGamma.L2R71BarrierRejectsPrecheck

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32ProductionCut
import DGamma.L2R71ProductionCutReadback

%default total
%unbound_implicits off

||| On any executable witness of the birth's real prefix, the immediate
||| physical barrier rejects all strict earlier cuts. Applies equally to a
||| root-input barrier and a shared-provision block at a licensed Remove.
export
0 barrierRejectsPrecheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (cuts : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  (0 barrier : ProductionBirthBarrier ne ke comp (beforeActionOccurrence birth)) ->
  (earlier : Nat) -> (0 strict : LT earlier (locatedActionOrdinal birth)) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier cuts = False
barrierRejectsPrecheck ne ke root comp birth cuts barrier earlier strict =
  trans (productionCutReadback ne ke comp cuts earlier) (productionBarrierExcludesEarlier ne ke comp barrier earlier strict)
