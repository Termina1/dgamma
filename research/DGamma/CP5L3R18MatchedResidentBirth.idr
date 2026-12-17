module DGamma.CP5L3R18MatchedResidentBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R18ResidentBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence about births, not present-day comparison. The input map will
||| select nameR; the right scan, not the historical raw-name image, must
||| authenticate which birth is current there. No retire/phase, parent-map
||| equation, table or endpoint clause is stored here.
public export
record L3R18MatchedResidentBirth
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)}
  {endL, endR : SystemState Nat Void (const Unit) Unit Void}
  (protocol : RegistrationProtocol Void (const Unit) Unit Void)
  (left : L3R15Cursor nameEq keyEq opsL endL)
  (right : L3R15Cursor nameEq keyEq opsR endR)
  (liveL, liveR : GenerationEnvironment Nat)
  (nameL, nameR, siteL : Nat) where
  constructor MkL3R18MatchedResidentBirth
  rightSite : Nat
  leftParent : Nat
  rightParent : Nat
  leftParentSite : Nat
  rightParentSite : Nat
  leftSlot : Nat
  rightSlot : Nat
  leftTag : Nat
  rightTag : Nat
  leftComponent : Component Void (const Unit) Unit Void
  rightComponent : Component Void (const Unit) Unit Void
  leftResident : L3R18ResidentBirth protocol left liveL nameL siteL
    leftParent leftParentSite leftSlot leftTag leftComponent
  rightResident : L3R18ResidentBirth protocol right liveR nameR rightSite
    rightParent rightParentSite rightSlot rightTag rightComponent
  0 structuralMatch : L3R17AlignedBirth (L3R17BornGenerated (nativeBirth leftResident))
    (L3R17BornGenerated (nativeBirth rightResident))
