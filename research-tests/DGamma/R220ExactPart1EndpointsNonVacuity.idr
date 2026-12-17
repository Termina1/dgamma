module DGamma.R220ExactPart1EndpointsNonVacuity

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5Def19OwnedIterations
import DGamma.CP5ExactActivePrograms
import DGamma.CP5ExactCanonicalExecution
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactPart1Endpoints
import DGamma.CP5ExactProjectSeed
import DGamma.CP5ExactProjectedAdvance
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactScannedSeed
import DGamma.CP5ExactSeedPrefix
import DGamma.CP5ExactUniformNative
import DGamma.CP5ExactUndoReadback
import DGamma.CP5ExactUniformSeed
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ReachedPruning
import DGamma.CP5VestigialPruning
import DGamma.CP5Theorem73ExactCanonical
import DGamma.Effects
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220Def19ExactNonVacuity
import DGamma.R220ExactConfluenceNonVacuity
import DGamma.R220ExactGuardCuts
import DGamma.R220ExactGuardMonoids
import DGamma.R220ExactGuardNonVacuity
import DGamma.R220ExactUniformNonVacuity
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220PairUnique
import DGamma.Section3Example
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 checkFixture : {endL, endR : PairState} ->
  (left : Transitions (r213PairCut 0) endL) -> (right : Transitions (r213PairCut 0) endR) ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) -> (cap : ExactSupportInputs r174ProvisionProtocol inputs) ->
  (alphL : PairGuardAlphabet left) -> (alphR : PairGuardAlphabet right) -> (modelL : ExactPairTape left) -> (modelR : ExactPairTape right) ->
  ((n : Nat) -> renameForward (currentNameBijection (endpointRenaming inputs)) n = n) ->
  ((actor : Nat) -> (row : L3R65ActiveRow pairNames endL actor) -> componentProvisions (activeComponent row) = DGamma.CalculusChecks.toyEmptySpec) ->
  ExactCanonicalExecution {protocol = r174ProvisionProtocol} inputs
checkFixture left right inputs cap alphL alphR modelL modelR names emptyActive =
  theorem73CanonicalOrderFreeExact left right inputs cap
    (fixturePhysicalRealization alphL modelL (exactAlignedL cap))
    (fixturePhysicalRealization alphR modelR (exactAlignedR cap))
    (fixturePhysicalObservation alphL modelL (exactAlignedL cap))
    (fixturePhysicalObservation alphR modelR (exactAlignedR cap))
    (fixtureUniformNative alphL modelL (exactAlignedL cap))
    (MkExactSeedCoordinates (fixtureUniformSourceEncoding alphL modelL (exactAlignedL cap))
      (fixtureUniformSourceCode alphL modelL (exactAlignedL cap))
      (fixtureUndoReadback alphL modelL (exactAlignedL cap))
      (fixtureUniformSourceDecode alphL modelL (exactAlignedL cap)))
    (fixtureOriginalHeadTotal alphL modelL (exactAlignedL cap)) pairExactIteratorLaws
    (\fl, fr, _, _, g => trans (fixtureForwardIdle (fixturePhysicalRole alphL (exactAlignedL cap) fl) g)
      (sym (fixtureForwardIdle (fixturePhysicalRole alphR (exactAlignedR cap) fr) g)))
    (pairExactUndoAgreement (currentNameBijection (endpointRenaming inputs)) names
      alphL alphR modelL modelR (exactAlignedL cap) (exactAlignedR cap) emptyActive)
    Refl (\g => MkL3R64MappedProjectedCut Refl (\n =>
      cong (\owner => bindings (effectTables (observePairGamma g) owner)) (sym (names n))))

0 pairSupportInputs : ExactSupportInputs {ne = pairNames} {ke = pairKeys} {left = pairAB} {right = pairBA} r174ProvisionProtocol pairInputs
pairSupportInputs = case r220ReachedHealth of
  (wf, empty, _, quietAB, goodAB, _, quietBA, goodBA, totalAB, totalBA) =>
    case r220ReachedDiscipline of
      (alignBA, disciplineBA, _) => MkExactSupportInputs (licensedAlignment r213PairPlan) alignBA r213PairDiscipline disciplineBA wf empty
        quietAB quietBA goodAB goodBA totalAB totalBA pairUniqueAB pairUniqueBA pairControls

||| The actual R214/R220 originals instantiate the end-to-end result:
||| the R214 scan and retained slots index the very deck whose least
||| checked execution has both endpoint observations. No seed or winner
||| is supplied, even though these originals have no closings.
export
0 licensedPairExactCanonicalEndpoints : ExactCanonicalExecution {ne = pairNames} {ke = pairKeys}
  {protocol = r174ProvisionProtocol} {left = pairAB} {right = pairBA} pairInputs
licensedPairExactCanonicalEndpoints = checkFixture pairAB pairBA pairInputs pairSupportInputs
  pairABAlphabet pairBAAlphabet pairExactAB pairExactBA pairEndpointNamesLiteral pairABActiveDeclarations

||| Read back the physical R214 inventory from the certificate without
||| forcing the concrete R214 scan or the search during elaboration.
export
0 pairExactCanonicalRetainedWord :
  (chosen : ExactCanonicalExecution {ne = pairNames} {ke = pairKeys}
    {protocol = r174ProvisionProtocol} {left = pairAB} {right = pairBA} pairInputs) ->
  ReachedRetainedWord pairNames pairKeys (closingNames (leftFinalIndex (generatedRegistrationTree pairInputs))) Z pairAB
    (seedSlots (exactProjectedSeed (generatedSeed (exactCanonicalSeed chosen))))
pairExactCanonicalRetainedWord chosen = exactCanonicalRetainedWord chosen

public export
0 pairTapeHasStep : {initial, final : PairState} -> Transitions initial final -> Bool
pairTapeHasStep NoTransitions = False
pairTapeHasStep (MoreTransitions _ _) = True

0 relatedToAbsent : {0 cell : Maybe PairFiber} -> MaybeFiberRelatedBy identityNameBijection cell Nothing -> cell = Nothing
relatedToAbsent RenamedAbsent = Refl

0 nonemptyFromRetained : {initial, endL, endR : PairState} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right} ->
  (chosen : CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys initial) ->
  ExactBilateralEndpoint inputs (certifiedFinal chosen) -> (actor : Nat) ->
  Not (Elem actor (closingNames (leftFinalIndex (generatedRegistrationTree inputs)))) ->
  lookupFiber @{pairNames} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} actor (registry initial) = Nothing ->
  Not (lookupFiber @{pairNames} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} actor (registry endL) = Nothing) -> pairTapeHasStep (certifiedTrace chosen) = True
nonemptyFromRetained (MkCertifiedActionTrace _ NoTransitions _) endpoints actor kept absent wasPresent =
  void (wasPresent (trans (sym (pruningLookupOutside (pruningSteps (selectedPruneL endpoints)) actor kept))
    (relatedToAbsent (replace {p = MaybeFiberRelatedBy identityNameBijection _} absent
      (renamedControls (selectedPrunedControlsL endpoints) actor)))))
nonemptyFromRetained (MkCertifiedActionTrace _ (MoreTransitions _ _) _) _ _ _ _ _ = Refl

||| Any certificate at these actual originals really selects a native
||| move: the retained registrar cannot match its absent origin entry.
export
0 pairExactCanonicalHasStep :
  (chosen : ExactCanonicalExecution {ne = pairNames} {ke = pairKeys} {protocol = r174ProvisionProtocol} {left = pairAB} {right = pairBA} pairInputs) ->
  pairTapeHasStep (certifiedTrace (exactCanonicalTrace chosen)) = True
pairExactCanonicalHasStep chosen = nonemptyFromRetained {inputs = pairInputs}
  (exactCanonicalTrace chosen) (exactCanonicalObservations chosen) 0
  (\omitted => uninhabited (replace {p = Elem 0} (cong (map generationName) pairABDeletedEmpty) omitted)) Refl alive
  where
    0 alive : lookupFiber @{pairNames} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
      0 (registry (r213PairCut 18)) = Nothing -> Void
    alive Refl impossible
