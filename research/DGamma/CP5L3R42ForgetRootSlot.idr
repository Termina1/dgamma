module DGamma.CP5L3R42ForgetRootSlot

import DGamma.CP5L3R42RootBirthSlot

%default total
%unbound_implicits off

||| Drop slot and physical sites, retaining the native static fields.
public export
l3r42ForgetRootSlot : {component : Type} ->
  Maybe (L3R42RootBirthSlot component, Bool) -> Maybe (component, Bool)
l3r42ForgetRootSlot Nothing = Nothing
l3r42ForgetRootSlot (Just (slot, retired)) = Just (rootBirthComponent slot, retired)
