module DGamma.CP5L3R17PendingSlotUnique

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17PendingSlot
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| For one observed pending suffix of one parent program, the slot is
||| fixed even when tags repeat. This does not identify two observations of
||| that suffix across repeated activations or multiple inserts at the slot.
public export
0 l3r17PendingSlotUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} ->
  {parent : name} -> {child : Component key value world error} ->
  {source : SystemState name key value world error} ->
  {yielded : ParentRegistrationYield protocol nameEq parent child source} ->
  {slotL, slotR : Nat} -> L3R17PendingSlot yielded slotL -> L3R17PendingSlot yielded slotR -> slotL = slotR
l3r17PendingSlotUnique {yielded} left right =
  trans (sym (exactSlot left))
    (trans (recoverLength (consumed left) (consumed right)
      (sourceStep yielded :: sourceContinuation yielded)
      (trans (sym (exactSuffix left)) (exactSuffix right))) (exactSlot right))
  where
    0 countJoin : {a : Type} -> (before, afterList : List a) ->
      length (before ++ afterList) = length before + length afterList
    countJoin [] _ = Refl
    countJoin (_ :: rest) afterList = cong S (countJoin rest afterList)

    0 recoverLength : {a : Type} -> (beforeL, beforeR, pending : List a) ->
      beforeL ++ pending = beforeR ++ pending -> length beforeL = length beforeR
    recoverLength beforeL beforeR pending same = plusLeftCancel (length pending)
      (length beforeL) (length beforeR)
      (trans (plusCommutative (length pending) (length beforeL))
        (trans joined (plusCommutative (length beforeR) (length pending))))
      where
        0 joined : length beforeL + length pending = length beforeR + length pending
        joined = trans (sym (countJoin beforeL pending)) (trans (cong length same) (countJoin beforeR pending))
