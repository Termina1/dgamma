module DGamma.CP5L3R20ActivationPair

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R20NativeOpening
import Decidable.Equality

%default total
%unbound_implicits off

||| Pair two actual openings of structurally aligned parent births with
||| equal local episode ranks. Physical Begin ordinals, raw parent names,
||| and parent birth ordinals need not be equal across the tapes.
public export
record L3R20ActivationPair
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)}
  {endL, endR : SystemState Nat Void (const Unit) Unit Void}
  (protocol : RegistrationProtocol Void (const Unit) Unit Void)
  (left : L3R15Cursor nameEq keyEq opsL endL)
  (right : L3R15Cursor nameEq keyEq opsR endR) where
  constructor MkL3R20ActivationPair
  ownerL : Nat
  birthL : Nat
  openingL : Nat
  ownerR : Nat
  birthR : Nat
  openingR : Nat
  openingRank : Nat
  0 componentL : Component Void (const Unit) Unit Void
  0 componentR : Component Void (const Unit) Unit Void
  0 leftBorn : L3R17Birth protocol left ownerL birthL componentL
  0 rightBorn : L3R17Birth protocol right ownerR birthR componentR
  0 leftMarker : L3R20NativeOpening left ownerL birthL openingL openingRank
  0 rightMarker : L3R20NativeOpening right ownerR birthR openingR openingRank
  0 alignedParents : L3R17AlignedBirth leftBorn rightBorn
