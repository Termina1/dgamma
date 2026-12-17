module DGamma.CP5L3R6DiscardIndexBirthAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RegistrationParentBirthSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A discard preserves the same genuine birth authentication as the native
||| Insert update; the additional deleted stamp cannot invent a parent birth.
export
0 l3r6DiscardIndexBirthAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> (ordinal : Nat) ->
  (index : RegistrationIndexState name) -> (child, parent : name) ->
  (component : Component key value world error) ->
  (occurrence : LocatedActionOccurrence (OInsert child (ChildOf parent) component) whole) ->
  (0 position : locatedActionOrdinal occurrence = ordinal) ->
  (0 births : RegistrationIndexBirths name key world error value whole index) ->
  RegistrationIndexBirths name key world error value whole
    (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index)
l3r6DiscardIndexBirthAdvance {name} {key} {world} {error} {value} nameEq whole ordinal index child parent component occurrence position births =
  registrationIndexBirthsRetarget name key world error value whole
    (advanceRegistrationIndex @{nameEq} ordinal (OInsert child (ChildOf parent) component) index)
    (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index) Refl Refl
    (registrationIndexBirthAction name key world error value nameEq whole ordinal
      (OInsert child (ChildOf parent) component) index occurrence position births)
