module DGamma.CP5L3R31MatchedResidentSources

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21ExactMatch
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22RetainedStateAtStamp
import DGamma.CP5L3R22StateAt
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R31BackwardResident
import DGamma.CP5L3R31ForwardResident
import DGamma.CP5L3R31ResidentSource
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both scanner query directions locate the same physical birth sources as
||| both directions of the R18 resident match. Compare state readbacks, not
||| proof tokens or merely terminal registries.
public export
0 l3r31MatchedResidentSources : (fromRight : Bool) ->
  ( beforeBirth (cutL (l3r22R21ExactMatch fromRight)) = cutState (birthCursor (nativeBirth (leftResident l3r31ForwardResident))),
    beforeBirth (cutR (l3r22R21ExactMatch fromRight)) = cutState (birthCursor (nativeBirth (rightResident l3r31ForwardResident))),
    beforeBirth (cutR (l3r22R21ExactMatch fromRight)) = cutState (birthCursor (nativeBirth (leftResident l3r31BackwardResident))),
    beforeBirth (cutL (l3r22R21ExactMatch fromRight)) = cutState (birthCursor (nativeBirth (rightResident l3r31BackwardResident))) )
l3r31MatchedResidentSources fromRight =
  ( link (cutL (l3r22R21ExactMatch fromRight)) (leftResident l3r31ForwardResident) Refl,
    link (cutR (l3r22R21ExactMatch fromRight)) (rightResident l3r31ForwardResident)
      (cong generationBirthOrdinal (justInjective (sameStamp (rightResident l3r31ForwardResident)))),
    link (cutR (l3r22R21ExactMatch fromRight)) (leftResident l3r31BackwardResident) Refl,
    link (cutL (l3r22R21ExactMatch fromRight)) (rightResident l3r31BackwardResident)
      (cong generationBirthOrdinal (justInjective (sameStamp (rightResident l3r31BackwardResident)))) )
  where
    0 link : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
      {ops : List (Action Nat Void (const Unit) Unit Void)} ->
      {end : SystemState Nat Void (const Unit) Unit Void} ->
      {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
      {origin : L3R15Cursor nameEq keyEq ops end} ->
      {live : GenerationEnvironment Nat} ->
      {child, site, parent, parentSite, slot, tag : Nat} ->
      {component : Component Void (const Unit) Unit Void} ->
      {event : RegistrationEvent Nat Void Unit Void (const Unit)} ->
      (observed : L3R22RetainedCut nameEq (cutTape origin) event) ->
      (resident : L3R18ResidentBirth protocol origin live child site parent parentSite slot tag component) ->
      generationBirthOrdinal (eventChildGeneration event) = site ->
      beforeBirth observed = cutState (birthCursor (nativeBirth resident))
    link {origin} observed resident siteExact = justInjective
      (trans (sym (l3r22RetainedStateAtStamp observed))
        (trans (cong (\site => l3r22StateAt site (cutTape origin)) siteExact) (l3r31ResidentSource resident)))
