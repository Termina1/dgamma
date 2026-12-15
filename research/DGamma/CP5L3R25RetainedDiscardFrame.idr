module DGamma.CP5L3R25RetainedDiscardFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Consuming a retained iterator position does not change discard history.
public export
0 l3r25RetainedDiscardFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (site : Nat) -> (index : RegistrationIndexState name) ->
  (child, parent : name) -> (component : Component key value world error) ->
  indexedDeletedGenerations (advanceSurvivingRegistrationIndex @{nameEq} site child parent component index) =
    indexedDeletedGenerations index
l3r25RetainedDiscardFrame {name} nameEq site (MkRegistrationIndexState live activations counts deleted)
  child parent component = seen (lookupParentActivation @{nameEq} parent activations) Refl
  where
    0 seen : (observed : Maybe (RegistrationActivation name)) ->
      lookupParentActivation @{nameEq} parent activations = observed ->
      indexedDeletedGenerations (advanceSurvivingRegistrationIndex @{nameEq} site child parent component
        (MkRegistrationIndexState live activations counts deleted)) = deleted
    seen Nothing exact = rewrite exact in Refl
    seen (Just activation) exact = rewrite exact in Refl
