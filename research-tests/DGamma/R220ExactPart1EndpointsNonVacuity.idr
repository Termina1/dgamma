module DGamma.R220ExactPart1EndpointsNonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ExactLicensedEndpoint
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactSelectedEffects
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedPruning
import DGamma.CP5Theorem73ExactPart1
import DGamma.Effects
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220Def19ExactNonVacuity
import DGamma.R220ExactConfluenceNonVacuity
import DGamma.R220ExactGuardMonoids
import DGamma.R220ExactGuardNonVacuity
import DGamma.R220NormalFormSelection
import DGamma.R220NormalFormTape
import DGamma.R220NormalFormWord
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220PairUnique
import DGamma.Section3Example
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 fixtureSeedRealization : ExactPhysicalRealization pairNames pairKeys (licensedTrace licensedPairNormalPlan) PairStage pairStageEffect
fixtureSeedRealization = fixturePhysicalRealization pairNormalAlphabet pairExactNormal (wordAligned licensedPairPlanWord)

0 exactFixtureWinnerModel : (chosen : (end : PairState ** Transitions (r213PairCut 0) end)) ->
  chosen = (r213PairCut 18 ** licensedTrace licensedPairNormalPlan) ->
  (mr : ExactPhysicalRealization pairNames pairKeys (DPair.snd chosen) PairStage pairStageEffect **
    (ExactSelectedRealization fixtureSeedRealization mr, ExactPairedUndo identityNameBijection fixtureSeedRealization mr))
exactFixtureWinnerModel _ Refl = (fixtureSeedRealization **
  (sameFixtureRetiming pairNormalAlphabet pairNormalAlphabet pairExactNormal pairExactNormal
    (wordAligned licensedPairPlanWord) (wordAligned licensedPairPlanWord),
   pairExactUndoAgreement identityNameBijection (\_ => Refl) pairNormalAlphabet pairNormalAlphabet pairExactNormal pairExactNormal
    (wordAligned licensedPairPlanWord) (wordAligned licensedPairPlanWord) pairABActiveDeclarations))

0 fixtureLeastWordIdentity : (0 empty : bindings (registry (r213PairCut 0)) = []) -> empty = Refl ->
  (best : LeastCheckedWord pairRank PairLicensed
    (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) empty pairEdge pairLabel pairConcretePermit)
    (allOccurrenceOrders pairNormalDomain)) -> selectedWord best = pairNormalIDs
fixtureLeastWordIdentity _ Refl best = case pairLeastFromAudit pairConcretePermit pairAttemptAccepted of
  (audited ** exact) => trans (leastCheckedIDsUnique best audited) exact

0 realizeExactFixtureMinimum : RealizeLicensedMinimum pairExactSeed {sr = PairStage} {er = pairStageEffect} fixtureSeedRealization
realizeExactFixtureMinimum best _ _ = exactFixtureWinnerModel
  (certifiedFinal (reachedSelectionExecution (selectedWitness best)) ** certifiedTrace (reachedSelectionExecution (selectedWitness best)))
  (exactFixtureTapeReadback (selectedWitness best) (fixtureLeastWordIdentity (seedEmptyOrigin pairExactSeed) pairExactSeedEmpty best))

0 pairExactSeedProjection : CanonicalEndpointRelation Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys
  (r213PairCut 18) (r213PairCut 18)
pairExactSeedProjection = MkCanonicalEndpointRelation [] [] (MkEffectStateRelated Refl (\_ => Refl))
  (\actor, _ => fiberControlMaybeReflexive (lookupFiber {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
    @{pairNames} actor (registry (r213PairCut 18))))
  (\_, none => void (uninhabited none)) (\_, none => void (uninhabited none))

0 pairExactSeedScope : endpointWithdrawnNames pairExactSeedProjection = closingNames (leftFinalIndex (generatedRegistrationTree pairInputs))
pairExactSeedScope = sym (cong (map generationName) pairABDeletedEmpty)

||| The actual least licensed selection from the checked seed has both
||| observations at each original R214/R220 endpoint. The fixture audit
||| identifies the genuine minimum only to realize its physical callbacks;
||| neither the winner nor an endpoint match is a premise to the search.
export
0 licensedPairExactCanonicalEndpoints : ExactLicensedCanonicalResult pairInputs pairExactSeed
licensedPairExactCanonicalEndpoints = exactCanonicalFromLicensedSeed pairInputs licensedPairExactConfluence pairExactSeed
  pairExactSeedProjection pairExactSeedScope pairUniqueNormal Refl fixtureSeedRealization realizeExactFixtureMinimum
