module DGamma.CP5L3R22CutActivationLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22RetainedCut
import Decidable.Equality

%default total
%unbound_implicits off

||| The retained packet's activated parent is precisely the row read at
||| its native source, not a row reconstructed from the endpoint registry.
public export
0 l3r22CutActivationLookup :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut nameEq whole event) ->
  lookupParentActivation @{nameEq} (eventParent event) (indexedParentActivations (birthIndex cut)) =
    Just (survivingActivation (retainedAtCut cut))
l3r22CutActivationLookup
  (MkL3R22RetainedCut _ (MkRegistrationIndexState _ _ _ _) _ _ _ _ _ _ indexed retained) =
    trans (sym (cong eventParentActivation indexed)) (survivingActivationPresent retained)
