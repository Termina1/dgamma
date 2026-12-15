module DGamma.CP5L3R32LocateR18Birth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LocateCursorHead
import DGamma.CP5L3R32LocatedGeneratedBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the rank, slot and parent provenance of a native birth, preserving
||| its physical insertion, exact original tape and original birth component.
public export
0 l3r32LocateR18Birth :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {first, finalState : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first finalState} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops finalState} ->
  {child, site, parent, parentSite, slot, tag : Nat} ->
  {component : Component Void (const Unit) Unit Void} ->
  L3R17GeneratedBirth protocol origin child site parent parentSite slot tag component ->
  (the (start : SystemState Nat Void (const Unit) Unit Void ** Transitions start finalState)
    (cutState origin ** cutTape origin)) = (first ** tape) ->
  (birth : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) tape child
    (MkRegistrationGeneration child site) ** birthComponent birth = component)
l3r32LocateR18Birth {child} {parent} {component} born Refl =
  case l3r17LocateCursorHead (birthCursor born) (nativePrefix born) of
    (located ** (siteExact, _)) => (MkL3R32LocatedGeneratedBirth parent component located
      (cong (MkRegistrationGeneration child) (sym siteExact)) ** Refl)
