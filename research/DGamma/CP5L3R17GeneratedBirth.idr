module DGamma.CP5L3R17GeneratedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17PendingSlot
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native birth evidence, independent of the survivor queue and A9. The
||| parent generation is read at the insertion cut, not at the endpoint.
public export
record L3R17GeneratedBirth
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {ops : List (Action Nat Void (const Unit) Unit Void)}
  {end : SystemState Nat Void (const Unit) Unit Void}
  (protocol : RegistrationProtocol Void (const Unit) Unit Void)
  (origin : L3R15Cursor nameEq keyEq ops end)
  (child, site, parent, parentSite, slot, tag : Nat)
  (childComponent : Component Void (const Unit) Unit Void) where
  constructor MkL3R17GeneratedBirth
  remaining : List (Action Nat Void (const Unit) Unit Void)
  birthCursor : L3R15Cursor nameEq keyEq (OInsert child (ChildOf parent) childComponent :: remaining) end
  birthSourceLive : GenerationEnvironment Nat
  0 nativePrefix : L3R17CursorPrefix origin site birthSourceLive birthCursor
  0 liveParentBirth : lookupCurrentGeneration @{nameEq} parent birthSourceLive =
    Just (MkRegistrationGeneration parent parentSite)
  0 parentBornEarlier : LT parentSite site
  birthYield : ParentRegistrationYield protocol nameEq parent childComponent (cutState birthCursor)
  0 nativeSlot : L3R17PendingSlot birthYield slot
  0 nativeYieldTag : yieldTag birthYield = tag
