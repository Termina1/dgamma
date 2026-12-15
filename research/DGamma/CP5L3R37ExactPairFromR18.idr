module DGamma.CP5L3R37ExactPairFromR18

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirthComponent
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R32LocateR18Birth
import DGamma.CP5L3R32LocatedGeneratedBirth
import DGamma.CP5L3R37ExactBirthPair
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal R18 native Insert occurrences and catalog-derived
||| equality, then forget the slot and ancestry witness. No final readback
||| of component equality is used to establish the common original payload.
public export
0 l3r37ExactPairFromR18 :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {firstL, firstR, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor nameEq keyEq opsL endL} -> {right : L3R15Cursor nameEq keyEq opsR endR} ->
  {liveL, liveR : GenerationEnvironment Nat} -> {nameL, nameR, siteL : Nat} ->
  (the (start : SystemState Nat Void (const Unit) Unit Void ** Transitions start endL)
    (cutState left ** cutTape left)) = (firstL ** tapeL) ->
  (the (start : SystemState Nat Void (const Unit) Unit Void ** Transitions start endR)
    (cutState right ** cutTape right)) = (firstR ** tapeR) ->
  L3R18MatchedResidentBirth protocol left right liveL liveR nameL nameR siteL ->
  L3R37ExactBirthPair nameEq tapeL tapeR liveR nameL nameR (MkRegistrationGeneration nameL siteL)
l3r37ExactPairFromR18 {nameEq} {tapeL} {tapeR} {liveR} {nameL} {nameR} {siteL} leftExact rightExact paired =
  case l3r32LocateR18Birth (nativeBirth (leftResident paired)) leftExact of
    (locatedL ** componentL) => case l3r32LocateR18Birth (nativeBirth (rightResident paired)) rightExact of
      (locatedR ** componentR) => certify locatedL locatedR
        (trans componentL (trans (l3r17AlignedBirthComponent (structuralMatch paired)) (sym componentR)))
  where
    0 certify :
      (born : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) tapeL nameL (MkRegistrationGeneration nameL siteL)) ->
      (peer : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) tapeR nameR (MkRegistrationGeneration nameR (rightSite paired))) ->
      birthComponent born = birthComponent peer ->
      L3R37ExactBirthPair nameEq tapeL tapeR liveR nameL nameR (MkRegistrationGeneration nameL siteL)
    certify (MkL3R32LocatedGeneratedBirth parentL payloadL (MkLocatedActionOccurrence beforeL afterL priorL edgeL restL actionL exactL) atL)
      (MkL3R32LocatedGeneratedBirth parentR payloadR (MkLocatedActionOccurrence beforeR afterR priorR edgeR restR actionR exactR) atR) same =
      case same of
        Refl => MkL3R37ExactBirthPair payloadL parentL parentR
          (MkLocatedGeneratedRegistration beforeL afterL priorL edgeL restL actionL exactL)
          (MkLocatedGeneratedRegistration beforeR afterR priorR edgeR restR actionR exactR)
          atL (trans (sameStamp (rightResident paired)) (cong Just atR))
