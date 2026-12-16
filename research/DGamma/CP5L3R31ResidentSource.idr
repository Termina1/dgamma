module DGamma.CP5L3R31ResidentSource

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17PrefixSplit
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R22StateAt
import DGamma.CP5L3R22StateAtSplit
import Decidable.Equality

%default total
%unbound_implicits off

||| Read an R18 packet's actual native birth source at the packet's own
||| physical coordinate. This does not identify dependent proof tokens.
public export
0 l3r31ResidentSource :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  {live : GenerationEnvironment Nat} ->
  {child, site, parent, parentSite, slot, tag : Nat} ->
  {component : Component Void (const Unit) Unit Void} ->
  (resident : L3R18ResidentBirth protocol origin live child site parent parentSite slot tag component) ->
  l3r22StateAt site (cutTape origin) = Just (cutState (birthCursor (nativeBirth resident)))
l3r31ResidentSource {origin} resident = case l3r17PrefixSplit (nativePrefix (nativeBirth resident)) of
  (prior ** (exact, count)) => trans (cong2 l3r22StateAt (sym count) (sym exact))
    (l3r22StateAtSplit prior (cutTape (birthCursor (nativeBirth resident))))
