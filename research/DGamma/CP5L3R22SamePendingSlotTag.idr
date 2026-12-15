module DGamma.CP5L3R22SamePendingSlotTag

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17PendingSlot
import DGamma.CP5L3R22PendingSlotTagWord
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Same declared tag word and same independently observed slot imply the
||| same pending tag. A matched scanner position is not a premise that can
||| replace the slot equality, and repeated tags do not break this direction.
public export
0 l3r22SamePendingSlotTag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {parentL, parentR : name} -> {childL, childR : Component key value world error} ->
  {beforeL, beforeR : SystemState name key value world error} ->
  {yieldL : ParentRegistrationYield protocol nameEq parentL childL beforeL} ->
  {yieldR : ParentRegistrationYield protocol nameEq parentR childR beforeR} ->
  {slotL, slotR : Nat} -> L3R17PendingSlot yieldL slotL -> L3R17PendingSlot yieldR slotR ->
  map registrationYieldTag (componentProgram (fiberComponent (parentFiberAtYield yieldL))) =
    map registrationYieldTag (componentProgram (fiberComponent (parentFiberAtYield yieldR))) ->
  slotL = slotR -> yieldTag yieldL = yieldTag yieldR
l3r22SamePendingSlotTag slotL slotR sameProgram sameSlot =
  headTag (trans (sym (l3r22PendingSlotTagWord slotL))
    (trans (cong2 drop sameSlot sameProgram) (l3r22PendingSlotTagWord slotR)))
  where
    0 headTag : {tagL, tagR : Nat} -> {tailL, tailR : List (Maybe Nat)} ->
      Just tagL :: tailL = Just tagR :: tailR -> tagL = tagR
    headTag Refl = Refl
