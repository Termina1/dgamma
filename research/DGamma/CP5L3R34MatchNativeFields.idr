module DGamma.CP5L3R34MatchNativeFields

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Build one matched row directly from native fields. Both residence
||| proofs use the same birth packets that the alignment refers to.
public export
0 l3r34MatchNativeFields :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor nameEq keyEq opsL endL} ->
  {right : L3R15Cursor nameEq keyEq opsR endR} ->
  {nameL, nameR, siteL, siteR, parentL, parentR, parentSiteL, parentSiteR, slotL, slotR, tagL, tagR : Nat} ->
  {componentL, componentR : Component Void (const Unit) Unit Void} ->
  {liveL, liveR : GenerationEnvironment Nat} ->
  (birthL : L3R17GeneratedBirth protocol left nameL siteL parentL parentSiteL slotL tagL componentL) ->
  (birthR : L3R17GeneratedBirth protocol right nameR siteR parentR parentSiteR slotR tagR componentR) ->
  (0 paired : L3R17AlignedBirth (L3R17BornGenerated birthL) (L3R17BornGenerated birthR)) ->
  (lastL : Nat) -> (lastR : Nat) ->
  (0 scanL : GenerationTraceScan nameEq (S siteL)
    (advanceGenerationEnvironment @{nameEq} siteL (OInsert nameL (ChildOf parentL) componentL) (birthSourceLive birthL))
    (cutTape (l3r15PopCursor (birthCursor birthL))) lastL liveL) ->
  (0 scanR : GenerationTraceScan nameEq (S siteR)
    (advanceGenerationEnvironment @{nameEq} siteR (OInsert nameR (ChildOf parentR) componentR) (birthSourceLive birthR))
    (cutTape (l3r15PopCursor (birthCursor birthR))) lastR liveR) ->
  (0 currentL : lookupCurrentGeneration @{nameEq} nameL liveL = Just (MkRegistrationGeneration nameL siteL)) ->
  (0 currentR : lookupCurrentGeneration @{nameEq} nameR liveR = Just (MkRegistrationGeneration nameR siteR)) ->
  (0 unbrokenL : L3R17LiveTail nameEq nameL (cutTape (l3r15PopCursor (birthCursor birthL)))) ->
  (0 unbrokenR : L3R17LiveTail nameEq nameR (cutTape (l3r15PopCursor (birthCursor birthR)))) ->
  L3R18MatchedResidentBirth protocol left right liveL liveR nameL nameR siteL
l3r34MatchNativeFields {siteR} {parentL} {parentR} {parentSiteL} {parentSiteR}
  {slotL} {slotR} {tagL} {tagR} {componentL} {componentR}
  birthL birthR paired lastL lastR scanL scanR currentL currentR unbrokenL unbrokenR =
    MkL3R18MatchedResidentBirth siteR parentL parentR parentSiteL parentSiteR slotL slotR tagL tagR componentL componentR
      (MkL3R18ResidentBirth birthL lastL scanL currentL unbrokenL)
      (MkL3R18ResidentBirth birthR lastR scanR currentR unbrokenR) paired
