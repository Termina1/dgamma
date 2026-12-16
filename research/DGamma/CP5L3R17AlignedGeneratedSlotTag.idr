module DGamma.CP5L3R17AlignedGeneratedSlotTag

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17GeneratedBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of slot and tag are separate necessary facts along a generated
||| alignment edge. It is not enough to share a parent generation.
public export
0 l3r17AlignedGeneratedSlotTag :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {originL : L3R15Cursor nameEq keyEq opsL endL} ->
  {originR : L3R15Cursor nameEq keyEq opsR endR} ->
  {nameL, nameR, siteL, siteR, parentL, parentR, parentSiteL, parentSiteR, slotL, slotR, tagL, tagR : Nat} ->
  {componentL, componentR : Component Void (const Unit) Unit Void} ->
  {left : L3R17GeneratedBirth protocol originL nameL siteL parentL parentSiteL slotL tagL componentL} ->
  {right : L3R17GeneratedBirth protocol originR nameR siteR parentR parentSiteR slotR tagR componentR} ->
  L3R17AlignedBirth (L3R17BornGenerated left) (L3R17BornGenerated right) ->
  (slotL = slotR, tagL = tagR)
l3r17AlignedGeneratedSlotTag (L3R17AlignGenerated _ _ slot tag _) = (slot, tag)
