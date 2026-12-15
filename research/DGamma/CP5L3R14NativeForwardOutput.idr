module DGamma.CP5L3R14NativeForwardOutput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyForwardTotal
import DGamma.CP5L3R14OutputCertificate
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual Table-1 edge: the result is that native map's returned state.
public export
0 l3r14NativeForwardOutput :
  {before, afterState : SystemState Nat Void (const Unit) Unit Void} ->
  (keyEq : DecEq Void) -> (edge : Transition before afterState) ->
  L3R14OutputCertificate keyEq (partialEffectMap edge)
l3r14NativeForwardOutput keyEq edge origin = case l3r7NoKeyForwardTotal edge origin of
  (output ** actual) => (output ** (actual, l3r7NoKeyEffectsEqual keyEq output origin))
