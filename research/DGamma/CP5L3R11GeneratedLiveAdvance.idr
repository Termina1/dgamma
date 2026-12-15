module DGamma.CP5L3R11GeneratedLiveAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Both classifications update the physical live stamp in the same way.
||| Counting a retained event and recording a discarded event do not touch it.
public export
0 l3r11GeneratedLiveAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (ordinal : Nat) -> (child, parent : name) ->
  (component : Component key value world error) -> (index : RegistrationIndexState name) ->
  (indexedLiveGenerations (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index) =
    advanceGenerationEnvironment @{nameEq} ordinal (OInsert child (ChildOf parent) component) (indexedLiveGenerations index),
   indexedLiveGenerations (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component index) =
    advanceGenerationEnvironment @{nameEq} ordinal (OInsert child (ChildOf parent) component) (indexedLiveGenerations index))
l3r11GeneratedLiveAdvance nameEq ordinal child parent component index@(MkRegistrationIndexState _ activations _ _) =
  (Refl, retained (lookupParentActivation @{nameEq} parent activations) Refl)
  where
    0 retained : (atParent : Maybe (RegistrationActivation name)) ->
      (0 readback : lookupParentActivation @{nameEq} parent activations = atParent) ->
      indexedLiveGenerations (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component index) =
        advanceGenerationEnvironment @{nameEq} ordinal (OInsert child (ChildOf parent) component) (indexedLiveGenerations index)
    retained Nothing readback = rewrite readback in Refl
    retained (Just _) readback = rewrite readback in Refl
