module DGamma.CP5L3R17ExternalBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R15Cursor
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Root provenance is anchored in the native external projection. Its
||| external input slot is separate from its physical tape coordinate.
public export
record L3R17ExternalBirth
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {ops : List (Action Nat Void (const Unit) Unit Void)}
  {end : SystemState Nat Void (const Unit) Unit Void}
  (origin : L3R15Cursor nameEq keyEq ops end)
  (root, site, externalSlot : Nat)
  (component : Component Void (const Unit) Unit Void) where
  constructor MkL3R17ExternalBirth
  rootOccurrence : LocatedActionOccurrence (OInsert root Root component) (cutTape origin)
  0 rootSite : locatedActionOrdinal rootOccurrence = site
  externalRows : List (Nat, Action Nat Void (const Unit) Unit Void)
  0 actualExternalRows : L3R12ExternalInputWord nameEq 0 (cutTape origin) externalRows
  0 rootInput : Elem (site, OInsert root Root component) externalRows
  0 rootInputSlot : elemToNat rootInput = externalSlot
