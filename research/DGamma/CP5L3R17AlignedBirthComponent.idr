module DGamma.CP5L3R17AlignedBirthComponent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17SameCatalogTag
import Decidable.Equality

%default total
%unbound_implicits off

||| A root uses the literal accepted external action's component. Generated
||| children use the real common catalog; no fiber equality is assumed.
public export
0 l3r17AlignedBirthComponent :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {originL : L3R15Cursor nameEq keyEq opsL endL} ->
  {originR : L3R15Cursor nameEq keyEq opsR endR} ->
  {nameL, nameR, siteL, siteR : Nat} ->
  {componentL, componentR : Component Void (const Unit) Unit Void} ->
  {left : L3R17Birth protocol originL nameL siteL componentL} ->
  {right : L3R17Birth protocol originR nameR siteR componentR} ->
  L3R17AlignedBirth left right -> componentL = componentR
l3r17AlignedBirthComponent (L3R17AlignExternal _ _) = Refl
l3r17AlignedBirthComponent (L3R17AlignGenerated left right slot tag parents) =
  l3r17SameCatalogTag (birthYield left) (birthYield right)
    (trans (nativeYieldTag left) (trans tag (sym (nativeYieldTag right))))
