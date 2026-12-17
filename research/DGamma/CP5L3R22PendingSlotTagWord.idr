module DGamma.CP5L3R22PendingSlotTagWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17PendingSlot
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the tag of an independently authenticated pending program slot.
||| The exact suffix, not a search for a matching tag, places the head.
public export
0 l3r22PendingSlotTagWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {parent : name} -> {child : Component key value world error} ->
  {source : SystemState name key value world error} -> {slot : Nat} ->
  {yielded : ParentRegistrationYield protocol nameEq parent child source} ->
  L3R17PendingSlot yielded slot ->
  drop slot (map registrationYieldTag (componentProgram (fiberComponent (parentFiberAtYield yielded)))) =
    Just (yieldTag yielded) :: map registrationYieldTag (sourceContinuation yielded)
l3r22PendingSlotTagWord {yielded} placed =
  rewrite sym (exactSlot placed) in rewrite exactSuffix placed in
    trans (dropMappedPrefix registrationYieldTag (consumed placed) (sourceStep yielded :: sourceContinuation yielded))
      (cong (\head => head :: map registrationYieldTag (sourceContinuation yielded)) (stepYieldsTag yielded))
  where
    0 dropMappedPrefix : {a, b : Type} -> (f : a -> b) -> (prior, rest : List a) ->
      drop (length prior) (map f (prior ++ rest)) = map f rest
    dropMappedPrefix f [] rest = Refl
    dropMappedPrefix f (_ :: prior) rest = dropMappedPrefix f prior rest
