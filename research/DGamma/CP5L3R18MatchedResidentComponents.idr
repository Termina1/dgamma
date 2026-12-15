module DGamma.CP5L3R18MatchedResidentComponents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirthComponent
import DGamma.CP5L3R17FrameGeneratedBirth
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Derive one static fact about current lookups from the actual fresh
||| insertions, uninterrupted suffixes and common-catalog birth alignment.
||| No parent renaming, phase, retire-bit or effect equality follows here.
public export
0 l3r18MatchedResidentComponents :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor nameEq keyEq opsL endL} ->
  {right : L3R15Cursor nameEq keyEq opsR endR} ->
  {liveL, liveR : GenerationEnvironment Nat} -> {nameL, nameR, siteL : Nat} ->
  L3R18MatchedResidentBirth protocol left right liveL liveR nameL nameR siteL ->
  map (fiberComponent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
    (lookupFiber @{nameEq} nameL (registry endL)) =
  map (fiberComponent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
    (lookupFiber @{nameEq} nameR (registry endR))
l3r18MatchedResidentComponents paired = case l3r17FrameGeneratedBirth
  (nativeBirth (leftResident paired)) (unbroken (leftResident paired)) of
    (_ ** (foundL, staticL, _)) => case l3r17FrameGeneratedBirth
      (nativeBirth (rightResident paired)) (unbroken (rightResident paired)) of
        (_ ** (foundR, staticR, _)) => trans (cong (map fiberComponent) foundL)
          (trans (cong Just (trans staticL (trans (l3r17AlignedBirthComponent (structuralMatch paired)) (sym staticR))))
            (sym (cong (map fiberComponent) foundR)))
