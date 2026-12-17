module DGamma.R220ExactPart1EndpointsNonVacuity

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5ExactLegalCuts
import DGamma.CP5ExactLicensedEndpoint
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5Def19OwnedIterations
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactSelectedEffects
import DGamma.CP5ExactUniformNative
import DGamma.CP5ExactActivePrograms
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedPruning
import DGamma.CP5Theorem73ExactPart1
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220Def19ExactNonVacuity
import DGamma.R220ExactConfluenceNonVacuity
import DGamma.R220ExactGuardMonoids
import DGamma.R220ExactGuardCuts
import DGamma.R220ExactUniformNonVacuity
import DGamma.R220ExactGuardNonVacuity
import DGamma.R220NormalFormSelection
import DGamma.R220NormalFormTape
import DGamma.R220NormalFormWord
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220PairUnique
import DGamma.Section3Example
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

0 originalPlanActions : {0 start, end : PairState} -> LicensedActions r174ProvisionProtocol pairNames pairKeys start end -> List PairAction
originalPlanActions LicensedEnd = []
originalPlanActions (LicensedHead action _ _ _ rest) = action :: originalPlanActions rest

0 originalPlanWord : {0 start, end : PairState} -> (plan : LicensedActions r174ProvisionProtocol pairNames pairKeys start end) ->
  CanonicalWord pairNames pairKeys (originalPlanActions plan) (licensedTrace plan)
originalPlanWord LicensedEnd = WordEnd
originalPlanWord (LicensedHead action tag checked _ rest) = WordStep action tag checked (licensedTrace rest) (originalPlanWord rest)

originalPairIDs : List Nat
originalPairIDs = [0,1,14,13,10,15,11,2,3,4,16,12,8,17,9,5,6,7]

0 originalPairWord : CanonicalWord pairNames pairKeys (map pairLabel originalPairIDs) pairAB
originalPairWord = originalPlanWord r213PairPlan

0 originalPairCoverage : All (\id => Elem id originalPairIDs) pairNormalIDs
originalPairCoverage =
  Here ::
  (There (Here)) ::
  (There (There (There (There (There (There (There (Here)))))))) ::
  (There (There (There (There (There (There (There (There (Here))))))))) ::
  (There (There (There (There (There (There (There (There (There (Here)))))))))) ::
  (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (Here)))))))))))))))) ::
  (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (Here))))))))))))))))) ::
  (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (Here)))))))))))))))))) ::
  (There (There (Here))) ::
  (There (There (There (Here)))) ::
  (There (There (There (There (Here))))) ::
  (There (There (There (There (There (There (Here))))))) ::
  (There (There (There (There (There (Here)))))) ::
  (There (There (There (There (There (There (There (There (There (There (Here))))))))))) ::
  (There (There (There (There (There (There (There (There (There (There (There (Here)))))))))))) ::
  (There (There (There (There (There (There (There (There (There (There (There (There (Here))))))))))))) ::
  (There (There (There (There (There (There (There (There (There (There (There (There (There (There (Here))))))))))))))) ::
  (There (There (There (There (There (There (There (There (There (There (There (There (There (Here)))))))))))))) :: []

0 fixtureMember : {0 ids : List Nat} -> {0 id : Nat} -> All (\n => Elem n originalPairIDs) ids -> Elem id ids -> Elem id originalPairIDs
fixtureMember (head :: _) Here = head
fixtureMember (_ :: tail) (There later) = fixtureMember tail later

0 fixtureSeedInOriginal : NativeActionInclusion (licensedTrace licensedPairNormalPlan) pairAB
fixtureSeedInOriginal at = case nativeIDOfOccurrence pairLabel pairNormalIDs licensedPairPlanWord at of
  (_ ** (_, member, label)) => DPair.fst (nativeOccurrenceAtID pairLabel originalPairIDs originalPairWord
    (fixtureMember originalPairCoverage member) label)

0 pairExactSeedProjection : CanonicalEndpointRelation Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys
  (r213PairCut 18) (r213PairCut 18)
pairExactSeedProjection = MkCanonicalEndpointRelation [] [] (MkEffectStateRelated Refl (\_ => Refl))
  (\actor, _ => fiberControlMaybeReflexive (lookupFiber {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
    @{pairNames} actor (registry (r213PairCut 18))))
  (\_, none => void (uninhabited none)) (\_, none => void (uninhabited none))

0 pairExactSeedScope : endpointWithdrawnNames pairExactSeedProjection = closingNames (leftFinalIndex (generatedRegistrationTree pairInputs))
pairExactSeedScope = sym (cong (map generationName) pairABDeletedEmpty)

0 checkFixture : {endL, endR, seedEnd : PairState} ->
  (left : Transitions (r213PairCut 0) endL) -> (right : Transitions (r213PairCut 0) endR) ->
  {seed : Transitions (r213PairCut 0) seedEnd} ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) -> (cap : ExactSupportInputs r174ProvisionProtocol inputs) ->
  (alphL : PairGuardAlphabet left) -> (alphR : PairGuardAlphabet right) -> (modelL : ExactPairTape left) -> (modelR : ExactPairTape right) ->
  ((n : Nat) -> renameForward (currentNameBijection (endpointRenaming inputs)) n = n) ->
  ((actor : Nat) -> (row : L3R65ActiveRow pairNames endL actor) -> componentProvisions (activeComponent row) = DGamma.CalculusChecks.toyEmptySpec) ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> PairAction} ->
  {permits : (id : Nat) -> ActionCatalogEntries r174ProvisionProtocol (label id)} -> {roster : List Nat} ->
  (source : ReachedLicensedSeed pairNames pairKeys r174ProvisionProtocol seed edge rank label permits roster) ->
  (projection : CanonicalEndpointRelation Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys endL seedEnd) ->
  endpointWithdrawnNames projection = closingNames (leftFinalIndex (generatedRegistrationTree inputs)) ->
  UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys seed -> NativeActionInclusion seed left ->
  ExactLicensedCanonicalResult inputs source
checkFixture left right inputs cap alphL alphR modelL modelR names emptyActive source projection scope unique include =
  theorem73CanonicalOrderFreeExactFromSeed left right inputs cap
    (fixturePhysicalRealization alphL modelL (exactAlignedL cap))
    (fixturePhysicalRealization alphR modelR (exactAlignedR cap))
    (fixturePhysicalObservation alphL modelL (exactAlignedL cap))
    (fixturePhysicalObservation alphR modelR (exactAlignedR cap)) pairExactIteratorLaws
    (\fl, fr, _, _, g => trans (fixtureForwardIdle (fixturePhysicalRole alphL (exactAlignedL cap) fl) g)
      (sym (fixtureForwardIdle (fixturePhysicalRole alphR (exactAlignedR cap) fr) g)))
    (pairExactUndoAgreement (currentNameBijection (endpointRenaming inputs)) names
      alphL alphR modelL modelR (exactAlignedL cap) (exactAlignedR cap) emptyActive)
    Refl (\g => MkL3R64MappedProjectedCut Refl (\n =>
      cong (\owner => bindings (effectTables (observePairGamma g) owner)) (sym (names n))))
    source projection scope unique include (fixtureUniformNative alphL modelL (exactAlignedL cap))

||| The actual least licensed selection from the checked seed has both
||| observations at the R214/R220 originals. Only source-alphabet inclusion
||| and the uniform checked-cursor interpretation are needed for readback.
export
0 licensedPairExactCanonicalEndpoints : ExactLicensedCanonicalResult pairInputs pairExactSeed
licensedPairExactCanonicalEndpoints = case r220ReachedHealth of
  (wf, empty, _, quietAB, goodAB, _, quietBA, goodBA, totalAB, totalBA) =>
    case r220ReachedDiscipline of
      (alignBA, disciplineBA, _) => checkFixture pairAB pairBA pairInputs
        (MkExactSupportInputs (licensedAlignment r213PairPlan) alignBA r213PairDiscipline disciplineBA wf empty
          quietAB quietBA goodAB goodBA totalAB totalBA pairUniqueAB pairUniqueBA pairControls)
        pairABAlphabet pairBAAlphabet pairExactAB pairExactBA pairEndpointNamesLiteral pairABActiveDeclarations
        pairExactSeed pairExactSeedProjection pairExactSeedScope pairUniqueNormal fixtureSeedInOriginal
