module DGamma.CP5L3R32ForgetR18Match

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirthComponent
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32LocateR18Birth
import DGamma.CP5L3R32LocatedGeneratedBirth
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget a stronger R18 native alignment down to the physical length pair.
||| Length equality comes from the births' catalog proof, not final rows.
public export
0 l3r32ForgetR18Match :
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
  L3R32BirthLengthAt Nat Void Unit Void (const Unit) nameEq tapeL tapeR
    liveR nameL nameR (MkRegistrationGeneration nameL siteL)
l3r32ForgetR18Match {nameR} leftExact rightExact paired =
  case l3r32LocateR18Birth (nativeBirth (leftResident paired)) leftExact of
    (locatedL ** componentL) => case l3r32LocateR18Birth (nativeBirth (rightResident paired)) rightExact of
      (locatedR ** componentR) => MkL3R32BirthLengthAt locatedL
        (MkRegistrationGeneration nameR (rightSite paired)) (sameStamp (rightResident paired)) locatedR
        (cong (\component => length (componentProgram component))
          (trans componentL (trans (l3r17AlignedBirthComponent (structuralMatch paired)) (sym componentR))))
