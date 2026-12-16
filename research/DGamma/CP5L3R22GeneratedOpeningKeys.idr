module DGamma.CP5L3R22GeneratedOpeningKeys

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Retained generated births change generation/count data but preserve
||| the complete activation table. The decision is the original lookup.
public export
0 l3r22GeneratedOpeningKeys :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (site : Nat) -> (child, parent : name) ->
  (component : Component key value world error) -> (index : RegistrationIndexState name) ->
  indexedParentActivations (advanceSurvivingRegistrationIndex @{nameEq} site child parent component index) =
    indexedParentActivations index
l3r22GeneratedOpeningKeys {name} nameEq site child parent component
  (MkRegistrationIndexState live activations counts deleted) =
    observed (lookupParentActivation @{nameEq} parent activations) Refl
  where
    0 observed : (seen : Maybe (RegistrationActivation name)) -> lookupParentActivation @{nameEq} parent activations = seen ->
      indexedParentActivations (advanceSurvivingRegistrationIndex @{nameEq} site child parent component
        (MkRegistrationIndexState live activations counts deleted)) = activations
    observed Nothing exact = rewrite exact in Refl
    observed (Just _) exact = rewrite exact in Refl
