module DGamma.CP5L3R17AlignedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Pair two particular births, not all births with the same tag. The child
||| arm recurs on the precise live parent generations and their observed
||| components, strictly earlier on each tape by the birth packets. This
||| structural relation does not assert activation matching or uniqueness.
public export
data L3R17AlignedBirth :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {originL : L3R15Cursor nameEq keyEq opsL endL} ->
  {originR : L3R15Cursor nameEq keyEq opsR endR} ->
  {nameL, nameR, siteL, siteR : Nat} ->
  {componentL, componentR : Component Void (const Unit) Unit Void} ->
  L3R17Birth protocol originL nameL siteL componentL ->
  L3R17Birth protocol originR nameR siteR componentR -> Type where
  L3R17AlignExternal :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
    {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
    {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
    {originL : L3R15Cursor nameEq keyEq opsL endL} ->
    {originR : L3R15Cursor nameEq keyEq opsR endR} ->
    {root, siteL, siteR, inputSlot : Nat} ->
    {component : Component Void (const Unit) Unit Void} ->
    (left : L3R17ExternalBirth originL root siteL inputSlot component) ->
    (right : L3R17ExternalBirth originR root siteR inputSlot component) ->
    L3R17AlignedBirth (L3R17BornExternal {protocol} left) (L3R17BornExternal {protocol} right)
  L3R17AlignGenerated :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
    {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
    {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
    {originL : L3R15Cursor nameEq keyEq opsL endL} ->
    {originR : L3R15Cursor nameEq keyEq opsR endR} ->
    {nameL, nameR, siteL, siteR, parentL, parentR, parentSiteL, parentSiteR, slotL, slotR, tagL, tagR : Nat} ->
    {componentL, componentR : Component Void (const Unit) Unit Void} ->
    (left : L3R17GeneratedBirth protocol originL nameL siteL parentL parentSiteL slotL tagL componentL) ->
    (right : L3R17GeneratedBirth protocol originR nameR siteR parentR parentSiteR slotR tagR componentR) ->
    {leftParent : L3R17Birth protocol originL parentL parentSiteL (fiberComponent (parentFiberAtYield (birthYield left)))} ->
    {rightParent : L3R17Birth protocol originR parentR parentSiteR (fiberComponent (parentFiberAtYield (birthYield right)))} ->
    (0 slotExact : slotL = slotR) -> (0 tagExact : tagL = tagR) ->
    (0 parents : L3R17AlignedBirth leftParent rightParent) ->
    L3R17AlignedBirth (L3R17BornGenerated left) (L3R17BornGenerated right)
