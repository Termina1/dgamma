module DGamma.CP5L3R31BackwardResident

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R31ForwardResident
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Reflect the same native resident evidence from demanded 2@5 to 1@3.
public export
0 l3r31BackwardResident :
  L3R18MatchedResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor True) (l3r21RetainedCursor False)
    (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True))
    (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)) 2 1 5
l3r31BackwardResident = reverseAt l3r31ForwardResident (residentSite l3r31ForwardResident)
  where
    0 residentSite : (packet : L3R18MatchedResidentBirth l3r14CrossedProtocol
      (l3r21RetainedCursor False) (l3r21RetainedCursor True)
      (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False))
      (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)) 1 2 3) ->
      rightSite packet = 5
    residentSite packet = cong generationBirthOrdinal (justInjective (sym (sameStamp (rightResident packet))))

    0 flipBirth :
      {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
      {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
      {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
      {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
      {originL : L3R15Cursor nameEq keyEq opsL endL} ->
      {originR : L3R15Cursor nameEq keyEq opsR endR} ->
      {nameL, nameR, siteL, siteR : Nat} ->
      {componentL, componentR : Component Void (const Unit) Unit Void} ->
      {first : L3R17Birth protocol originL nameL siteL componentL} ->
      {second : L3R17Birth protocol originR nameR siteR componentR} ->
      L3R17AlignedBirth first second -> L3R17AlignedBirth second first
    flipBirth (L3R17AlignExternal left right) = L3R17AlignExternal right left
    flipBirth (L3R17AlignGenerated left right slot tag parents) =
      L3R17AlignGenerated right left (sym slot) (sym tag) (flipBirth parents)

    0 reverseAt : (packet : L3R18MatchedResidentBirth l3r14CrossedProtocol
      (l3r21RetainedCursor False) (l3r21RetainedCursor True)
      (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False))
      (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)) 1 2 3) ->
      rightSite packet = 5 ->
      L3R18MatchedResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor True) (l3r21RetainedCursor False)
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True))
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)) 2 1 5
    reverseAt (MkL3R18MatchedResidentBirth site parL parR bornL bornR slotL slotR tagL tagR componentL componentR left right paired) exact =
      replace {p = \target => L3R18MatchedResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor True) (l3r21RetainedCursor False)
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True))
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)) 2 1 target}
        exact (MkL3R18MatchedResidentBirth 3 parR parL bornR bornL slotR slotL tagR tagL componentR componentL right left (flipBirth paired))
