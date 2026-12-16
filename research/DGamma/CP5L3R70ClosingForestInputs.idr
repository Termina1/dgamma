module DGamma.CP5L3R70ClosingForestInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R12CertifyExternalRoster
import DGamma.CP5L3R12CertifyFullNative
import DGamma.CP5L3R12CoupleExternalBirths
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12ExternalHeadFlag
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12ObservedWordSite
import DGamma.CP5L3R12PairExternalWords
import DGamma.CP5L3R12RegisterNativeLegs
import DGamma.CP5L3R12RootControlFlag
import DGamma.CP5L3R70ClosingForest
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
forestInputRoster : List (Nat, ForestAction)
forestInputRoster = [(0, OInsert 0 Root forestShort), (1, OInsert 1 Root forestLong), (12, ORetire 0), (13, ORetire 1)]

0 forestInputReadback : (side : Bool) ->
  l3r12ExternalRosterReadback forestNames 0 (forestTrace side) = forestInputRoster
forestInputReadback False = Refl
forestInputReadback True = Refl

0 forestExternal : (side : Bool) ->
  L3R12ExternalInputWord forestNames 0 (forestTrace side) forestInputRoster
forestExternal side =
  replace {p = L3R12ExternalInputWord forestNames 0 (forestTrace side)}
    (forestInputReadback side) (l3r12CertifyExternalRoster forestNames 0 (forestTrace side))

public export
forestIndex : RegistrationIndexState Nat
forestIndex = MkRegistrationIndexState
  [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 1),
   (2, MkRegistrationGeneration 2 3), (3, MkRegistrationGeneration 3 6)]
  [] [] [MkRegistrationGeneration 3 6, MkRegistrationGeneration 2 3]

0 forestRootClose : (side : Bool) -> L3R10WordSite 11 (drop 4 (forestWord side)) (LUnload (forestRoot side))
forestRootClose side = l3r12ObservedWordSite 11 (drop 4 (forestWord side)) Refl

0 forestMiddleClose : (side : Bool) -> L3R10WordSite 4 (drop 7 (forestWord side)) (LUnload 2)
forestMiddleClose side = l3r12ObservedWordSite 4 (drop 7 (forestWord side)) Refl

0 forestDiscardPlan : (side : Bool) ->
  L3R12DiscardPlan forestNames 0 emptyRegistrationIndex (forestWord side) 16 forestIndex []
forestDiscardPlan False =
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 0 0) 2) Refl (forestRootClose False) $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 2 3) 5) Refl (forestMiddleClose False) $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl L3R12PlanEnd
forestDiscardPlan True =
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 1 1) 2) Refl (forestRootClose True) $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanDrop (MkRegistrationActivation (MkRegistrationGeneration 2 3) 5) Refl (forestMiddleClose True) $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $
  L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl $ L3R12PlanSkip Refl L3R12PlanEnd

0 forestDiscardLeg : (side : Bool) ->
  L3R12NativeDiscardSegment forestNames 0 emptyRegistrationIndex (forestTrace side) 16 forestIndex
    (the (Transitions (forestFinal side) (forestFinal side)) NoTransitions)
forestDiscardLeg side = l3r12CertifyFullNative (forestDiscardPlan side) (forestLabels side)

public export
0 forestTree : RegistrationCorrespondenceByGeneration forestNames identityRegistrationGenerationBijection
  (forestTrace False) (forestTrace True)
forestTree = l3r12RegisterNativeLegs identityRegistrationGenerationBijection (forestDiscardLeg False) (forestDiscardLeg True)

0 forestEndpointNames : CurrentEndpointRenaming forestNames forestKeys identityRegistrationGenerationBijection
  (forestTrace False) (forestTrace True) forestTree
forestEndpointNames = MkCurrentEndpointRenaming identityNameBijection
  (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
  (\_, generation, current => Right (generation ** (Refl, current)))
  (\_, generation, current => Right (generation ** (Refl, current)))

||| Both exact generation scanners end at the same live roster, and both
||| classify 2 and 3 as closing births at their genuine unload occurrences.
public export
0 forestInputs : SameOrchestrationModuloGenerated forestNames forestKeys
  (forestTrace False) (forestTrace True)
forestInputs = MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection
  (l3r12PairExternalWords (forestExternal False) (forestExternal True))
  (l3r12CoupleExternalBirths (forestExternal False) (forestExternal True) (\_, _, _, _ => Refl))
  forestTree forestEndpointNames

export
0 forestInputMap : currentNameBijection (endpointRenaming forestInputs) = identityNameBijection
forestInputMap = Refl

export
0 forestHistoryMap : generatedGenerationBijection forestInputs = identityRegistrationGenerationBijection
forestHistoryMap = Refl
