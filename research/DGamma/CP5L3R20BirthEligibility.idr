module DGamma.CP5L3R20BirthEligibility

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20AlignedActivationPath
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence about these two actual candidate births, independent of
||| pool cardinality and both endpoint maps. The native-birth proof is
||| not manufactured from fingerprint equality.
public export
record L3R20BirthEligibility
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)}
  {endL, endR : SystemState Nat Void (const Unit) Unit Void}
  {protocol : RegistrationProtocol Void (const Unit) Unit Void}
  {left : L3R15Cursor nameEq keyEq opsL endL}
  {right : L3R15Cursor nameEq keyEq opsR endR}
  (pairs : List (L3R20ActivationPair protocol left right))
  (query : L3R18BirthCandidate protocol left)
  (selected : L3R18BirthCandidate protocol right) where
  constructor MkL3R20BirthEligibility
  0 sameRoot : externalRoot query = externalRoot selected
  0 sameExternalSlot : externalSlot query = externalSlot selected
  0 commonActivations : L3R20AlignedActivationPath pairs (localAncestry query) (localAncestry selected)
  0 alignedBirths : L3R17AlignedBirth (born query) (born selected)
