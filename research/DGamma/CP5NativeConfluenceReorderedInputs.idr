module DGamma.CP5NativeConfluenceReorderedInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R12CertifyExternalRoster
import DGamma.CP5L3R12CertifyFullNative
import DGamma.CP5L3R12CoupleExternalBirths
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12ObservedWordSite
import DGamma.CP5L3R12PairExternalWords
import DGamma.CP5L3R12RegisterNativeLegs
import DGamma.CP5L3R12ExternalHeadFlag
import DGamma.CP5L3R12RootControlFlag
import DGamma.CP5L3R13AssemblePhysicalA9
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlRowTransport
import DGamma.CP5L3R13UseObservedControlRows
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestInputs
import DGamma.CP5NativeConfluenceReorderedTape
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 inputRoster : List (Nat, ForestAction)
inputRoster = [(0, OInsert 0 Root forestShort), (1, OInsert 1 Root forestLong), (11, ORetire 0), (12, ORetire 1)]

0 externalReadback : (side : Bool) ->
  l3r12ExternalRosterReadback forestNames 0 (reorderedTrace side) = inputRoster
externalReadback False = Refl
externalReadback True = Refl

0 externalWord : (side : Bool) -> L3R12ExternalInputWord forestNames 0 (reorderedTrace side) inputRoster
externalWord side = replace {p = L3R12ExternalInputWord forestNames 0 (reorderedTrace side)}
  (externalReadback side) (l3r12CertifyExternalRoster forestNames 0 (reorderedTrace side))

0 rootClosingSite : (side : Bool) -> L3R10WordSite 11 (drop 4 (reorderedWord side)) (LUnload 0)
rootClosingSite False = l3r12ObservedWordSite 11 (drop 4 (reorderedWord False)) Refl
rootClosingSite True = l3r12ObservedWordSite 11 (drop 4 (reorderedWord True)) Refl

0 middleClosingSite : (side : Bool) ->
  L3R10WordSite (if side then 7 else 6) (drop 7 (reorderedWord side)) (LUnload 2)
middleClosingSite False = l3r12ObservedWordSite 6 (drop 7 (reorderedWord False)) Refl
middleClosingSite True = l3r12ObservedWordSite 7 (drop 7 (reorderedWord True)) Refl

0 indexBeforeSwap : RegistrationIndexState Nat
indexBeforeSwap = MkRegistrationIndexState (indexedLiveGenerations forestIndex)
  [(0, MkRegistrationActivation (MkRegistrationGeneration 0 0) 2),
   (2, MkRegistrationActivation (MkRegistrationGeneration 2 3) 5)]
  [] (indexedDeletedGenerations forestIndex)

0 discardTail : (side : Bool) ->
  L3R12DiscardPlan forestNames 13 indexBeforeSwap (drop 13 (reorderedWord side)) 16 forestIndex []
discardTail False = L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl L3R12PlanEnd
discardTail True = L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl L3R12PlanEnd

0 discardPlan : (side : Bool) ->
  L3R12DiscardPlan forestNames 0 emptyRegistrationIndex (reorderedWord side) 16 forestIndex []
discardPlan side =
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 0 0) 2) Refl (rootClosingSite side) $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 2 3) 5) Refl (middleClosingSite side) $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ discardTail side

0 discardLeg : (side : Bool) ->
  L3R12NativeDiscardSegment forestNames 0 emptyRegistrationIndex (reorderedTrace side) 16 forestIndex
    (the (Transitions (reorderedFinal side) (reorderedFinal side)) NoTransitions)
discardLeg side = l3r12CertifyFullNative (discardPlan side) (reorderedLabels side)

0 sameTree : RegistrationCorrespondenceByGeneration forestNames identityRegistrationGenerationBijection
  (reorderedTrace False) (reorderedTrace True)
sameTree = l3r12RegisterNativeLegs identityRegistrationGenerationBijection (discardLeg False) (discardLeg True)

0 endpointNames : CurrentEndpointRenaming forestNames forestKeys identityRegistrationGenerationBijection
  (reorderedTrace False) (reorderedTrace True) sameTree
endpointNames = MkCurrentEndpointRenaming identityNameBijection
  (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
  (\_, generation, current => Right (generation ** (Refl, current)))
  (\_, generation, current => Right (generation ** (Refl, current)))

||| Pair literal root commands, couple the two root birth stamps, and
||| scan both generated births into their actual closing windows.
public export
0 reorderedInputs : SameOrchestrationModuloGenerated forestNames forestKeys (reorderedTrace False) (reorderedTrace True)
reorderedInputs = MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection
  (l3r12PairExternalWords (externalWord False) (externalWord True))
  (l3r12CoupleExternalBirths (externalWord False) (externalWord True) (\_, _, _, _ => Refl))
  sameTree endpointNames

export
0 reorderedInputMap : currentNameBijection (endpointRenaming reorderedInputs) = identityNameBijection
reorderedInputMap = Refl

0 controlRoster : List (Nat, Bool, RegistrationGeneration Nat)
controlRoster = [(8, False, MkRegistrationGeneration 3 6), (9, False, MkRegistrationGeneration 2 3)]

0 observedControls : (side : Bool) -> l3r13ControlRoster forestNames 0 [] (reorderedTrace side) = controlRoster
observedControls False = Refl
observedControls True = Refl

0 sameControls : (side, other : Bool) ->
  L3R13ControlRowTransport (generationForward identityRegistrationGenerationBijection)
    (l3r13ControlRoster forestNames 0 [] (reorderedTrace side))
    (l3r13ControlRoster forestNames 0 [] (reorderedTrace other))
sameControls side other = l3r13UseObservedControlRows
  {stampMap = generationForward identityRegistrationGenerationBijection}
  (observedControls side) (observedControls other) (\(position, kind, generation), member => member)

||| A9 covers two actual retirements; it is not an empty-domain assertion.
export
0 reorderedA9 : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) forestNames
  (reorderedTrace False) (reorderedTrace True) (generatedGenerationBijection reorderedInputs)
reorderedA9 = l3r13AssemblePhysicalA9 forestNames (reorderedTrace False) (reorderedTrace True)
  identityRegistrationGenerationBijection (sameControls False True) (sameControls True False)

0 birthOrdinal : Nat -> Maybe Nat
birthOrdinal Z = Just 0
birthOrdinal (S Z) = Just 1
birthOrdinal (S (S Z)) = Just 3
birthOrdinal (S (S (S Z))) = Just 6
birthOrdinal (S (S (S (S _)))) = Nothing

0 birthSiteLaw : Nat -> ForestAction -> Type
birthSiteLaw site (OInsert n _ _) = birthOrdinal n = Just site
birthSiteLaw _ _ = Unit

0 birthSitesTail : (side : Bool) -> L3R10WordSiteLaws birthSiteLaw 13 (drop 13 (reorderedWord side))
birthSitesTail False = L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd
birthSitesTail True = L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd

0 birthSites : (side : Bool) -> L3R10WordSiteLaws birthSiteLaw 0 (reorderedWord side)
birthSites side =
  L3R10WordLawsNext Refl $ L3R10WordLawsNext Refl $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ birthSitesTail side

export
0 reorderedUnique : (side : Bool) ->
  UniqueRawNameInsertions Nat Void Unit Void (const Unit) forestNames forestKeys (reorderedTrace side)
reorderedUnique side = MkUniqueRawNameInsertions
  (\n, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    justInjective (trans (sym (atBirth n leftParent leftComponent left)) (atBirth n rightParent rightComponent right)))
  where
    0 atBirth : (n : Nat) -> (parent : Parent Nat) -> (component : ForestComponent) ->
      (birth : LocatedActionOccurrence (OInsert n parent component) (reorderedTrace side)) ->
      birthOrdinal n = Just (locatedActionOrdinal birth)
    atBirth n parent component birth = l3r10ConsumeSiteLaw {start = 0}
      (l3r10CheckedWordSite (reorderedLabels side) (locatedActionOrdinal birth) (OInsert n parent component)
        (rawClosingActionAtLocated Nat Void Unit Void (const Unit) (reorderedTrace side) (OInsert n parent component) birth))
      (birthSites side)
