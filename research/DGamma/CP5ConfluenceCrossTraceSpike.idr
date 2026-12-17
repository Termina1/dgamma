module DGamma.CP5ConfluenceCrossTraceSpike

import public DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O20OrientedPermutationSpike
import DGamma.CP5CanonicalEpisodeAlgebra
import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5AcceptedSupportTruthSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total

||| Literal-name one-step replay for actor-only bodies, by the finite
||| Cartesian crossing. This is the restricted case of Lemma 71; blocks
||| with attached roots cannot in general be exchanged at literal names.
public export
0 operationalAdjacentBlockSwapSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} ->
  (orderSwap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} ->
  (sourceTrace : Transitions initial sourceFinal) ->
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq
    sourceOrder sourceTrace) ->
  (sourcePremises : ReplayInvariantBundle name key world error value protocol
    nameEq keyEq sourceTrace) ->
  (0 sourceUnique : UniqueRawNameInsertions name key world error value nameEq keyEq sourceTrace) ->
  (applicableSafety : AdjacentActorSwapSafety name key world error value protocol nameEq
    keyEq orderSwap sourceTrace sourceBlocks sourcePremises) ->
  ((selected : name) -> (member : Elem selected sourceOrder) ->
    LegacyActorOnly selected (blockBody (decomposedBlock sourceBlocks selected member))) ->
  OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq
    orderSwap sourceTrace sourceBlocks sourcePremises applicableSafety
operationalAdjacentBlockSwapSpike nameEq keyEq protocol orderSwap sourceTrace sourceBlocks sourcePremises sourceUnique applicableSafety actorOnly =
  o19ActualOperationalBlockSwap nameEq keyEq protocol orderSwap sourceTrace sourceBlocks sourcePremises applicableSafety sourceUnique actorOnly

public export
0 operationalPermutationReplayCorrespondence :
  OperationalActorPermutation name key world error value protocol nameEq keyEq
    certificate sourceTrace sourceBlocks sourcePremises targetTrace ->
  RelationalReplayCorrespondence name key world error value sourceTrace targetTrace
operationalPermutationReplayCorrespondence
  (OperationalActorDone blocks premises) =
    MkRelationalReplayCorrespondence (\actor, generator => generator)
      (\observedKeyEq, actor, generator =>
        replayTraceGeneratorMapRespects observedKeyEq generator)
      (\actor, stage => stage)
      (\actor, stage, state => Refl)
operationalPermutationReplayCorrespondence
  (OperationalActorStep orderSwap restCertificate sourceBlocks sourcePremises
    safety step rest) =
      composeRelationalReplayCorrespondence (blockSwapReplayCorrespondence step)
        (operationalPermutationReplayCorrespondence rest)

public export
0 operationalPermutationOccurrenceCorrespondence :
  {sourceOrder, targetOrder : List name} ->
  {certificate : CertifiedActorPermutation name sourceOrder targetOrder} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {sourceTrace : Transitions initial sourceFinal} ->
  {sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq
    sourceOrder sourceTrace} ->
  {sourcePremises : ReplayInvariantBundle name key world error value protocol
    nameEq keyEq sourceTrace} ->
  {targetTrace : Transitions initial targetFinal} ->
  (replay : OperationalActorPermutation name key world error value protocol nameEq
    keyEq certificate sourceTrace sourceBlocks sourcePremises targetTrace) ->
  ActionRegistrationReplayCorrespondence name key world error value sourceTrace
    targetTrace
operationalPermutationOccurrenceCorrespondence {sourceTrace}
  (OperationalActorDone blocks premises) =
    identityActionRegistrationReplayCorrespondence sourceTrace
operationalPermutationOccurrenceCorrespondence
  (OperationalActorStep orderSwap restCertificate sourceBlocks sourcePremises
    safety step rest) =
      composeActionRegistrationReplayCorrespondence
        (blockSwapOccurrenceCorrespondence step)
        (operationalPermutationOccurrenceCorrespondence rest)

||| Endpoint quotients compose along the sealed operational permutation fold.
||| This is the O20-independent projection needed to package a replayed left
||| execution from O19 capital.
public export
0 operationalPermutationEndpoint :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {sourceOrder, targetOrder : List name} ->
  {certificate : CertifiedActorPermutation name sourceOrder targetOrder} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {sourceTrace : Transitions initial sourceFinal} ->
  {sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq
    sourceOrder sourceTrace} ->
  {sourcePremises : ReplayInvariantBundle name key world error value protocol
    nameEq keyEq sourceTrace} ->
  {targetTrace : Transitions initial targetFinal} ->
  OperationalActorPermutation name key world error value protocol nameEq keyEq
    certificate sourceTrace sourceBlocks sourcePremises targetTrace ->
  RelationalReplayEndpoint name key world error value nameEq keyEq sourceFinal
    targetFinal
operationalPermutationEndpoint nameEq keyEq
  (OperationalActorDone blocks premises) =
    relationalReplayEndpointReflexiveSpike nameEq keyEq _
      (replayFinalWellFormed premises)
operationalPermutationEndpoint nameEq keyEq
  (OperationalActorStep orderSwap restCertificate sourceBlocks sourcePremises
    safety step rest) =
      relationalReplayEndpointTransitiveSpike nameEq keyEq _ _ _
        (blockSwapEndpoint step)
        (operationalPermutationEndpoint nameEq keyEq rest)

||| External-input filtering is likewise transitive over the same sealed fold.
public export
0 operationalPermutationSameExternalInputs :
  (nameEq : DecEq name) ->
  {sourceOrder, targetOrder : List name} ->
  {certificate : CertifiedActorPermutation name sourceOrder targetOrder} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {sourceTrace : Transitions initial sourceFinal} ->
  {sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq
    sourceOrder sourceTrace} ->
  {sourcePremises : ReplayInvariantBundle name key world error value protocol
    nameEq keyEq sourceTrace} ->
  {targetTrace : Transitions initial targetFinal} ->
  OperationalActorPermutation name key world error value protocol nameEq keyEq
    certificate sourceTrace sourceBlocks sourcePremises targetTrace ->
  SameExternalOrchestration nameEq sourceTrace targetTrace
operationalPermutationSameExternalInputs nameEq
  (OperationalActorDone blocks premises) =
    sameExternalOrchestrationReflexiveSpike nameEq _
operationalPermutationSameExternalInputs nameEq
  (OperationalActorStep orderSwap restCertificate sourceBlocks sourcePremises
    safety step rest) =
      sameExternalOrchestrationTransitiveSpike nameEq
        (blockSwapSameExternalInputs step)
        (operationalPermutationSameExternalInputs nameEq rest)

||| Turn pointwise forward support preservation into membership in the right
||| canonical enumeration.  Uniqueness/order concerns remain owned by each
||| schedule's `LinearizesSupport`; this helper performs only one membership
||| elimination.
0 canonicalSupportOrderForwardFromTruth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {leftInitial, rightInitial, leftFinal, rightFinal :
    SystemState name key value world error} ->
  {leftTrace : Transitions leftInitial leftFinal} ->
  {rightTrace : Transitions rightInitial rightFinal} ->
  (renaming : NameBijection name) ->
  (leftSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq leftTrace) ->
  (rightSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq rightTrace) ->
  ((selected : name) ->
    (isSupported @{nameEq} @{keyEq} selected leftFinal = True) ->
    (isSupported @{nameEq} @{keyEq} (renameForward renaming selected)
      rightFinal = True)) ->
  (selected : name) -> Elem selected (supportOrder leftSchedule) ->
  Elem (renameForward renaming selected) (supportOrder rightSchedule)
canonicalSupportOrderForwardFromTruth nameEq keyEq protocol renaming
  leftSchedule rightSchedule supportForward selected selectedIn =
    orderComplete (supportLinearization rightSchedule)
      (renameForward renaming selected)
      (supportForward selected
        (orderSound (supportLinearization leftSchedule) selected selectedIn))

||| Symmetric membership lift for the inverse name map.
0 canonicalSupportOrderBackwardFromTruth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {leftInitial, rightInitial, leftFinal, rightFinal :
    SystemState name key value world error} ->
  {leftTrace : Transitions leftInitial leftFinal} ->
  {rightTrace : Transitions rightInitial rightFinal} ->
  (renaming : NameBijection name) ->
  (leftSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq leftTrace) ->
  (rightSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq rightTrace) ->
  ((selected : name) ->
    (isSupported @{nameEq} @{keyEq} selected rightFinal = True) ->
    (isSupported @{nameEq} @{keyEq} (renameBackward renaming selected)
      leftFinal = True)) ->
  (selected : name) -> Elem selected (supportOrder rightSchedule) ->
  Elem (renameBackward renaming selected) (supportOrder leftSchedule)
canonicalSupportOrderBackwardFromTruth nameEq keyEq protocol renaming
  leftSchedule rightSchedule supportBackward selected selectedIn =
    orderComplete (supportLinearization leftSchedule)
      (renameBackward renaming selected)
      (supportBackward selected
        (orderSound (supportLinearization rightSchedule) selected selectedIn))

||| Exact O19 set-matching assembly once both semantic support directions have
||| been obtained from the generation/current-endpoint correspondence.
0 canonicalSupportOrdersFromTruth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (renaming : NameBijection name) ->
  (leftSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq leftTrace) ->
  (rightSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq rightTrace) ->
  ((selected : name) ->
    (isSupported @{nameEq} @{keyEq} selected leftFinal = True) ->
    (isSupported @{nameEq} @{keyEq} (renameForward renaming selected)
      rightFinal = True)) ->
  ((selected : name) ->
    (isSupported @{nameEq} @{keyEq} selected rightFinal = True) ->
    (isSupported @{nameEq} @{keyEq} (renameBackward renaming selected)
      leftFinal = True)) ->
  MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq
    leftTrace rightTrace renaming leftSchedule rightSchedule
canonicalSupportOrdersFromTruth nameEq keyEq protocol leftTrace rightTrace
  renaming leftSchedule rightSchedule supportForward supportBackward =
    MkMappedCanonicalSupportOrders
      (canonicalSupportOrderForwardFromTruth nameEq keyEq protocol renaming
        leftSchedule rightSchedule supportForward)
      (canonicalSupportOrderBackwardFromTruth nameEq keyEq protocol renaming
        leftSchedule rightSchedule supportBackward)

public export
0 canonicalSupportOrdersMatchSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq
    leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)
canonicalSupportOrdersMatchSpike {name} {key} {world} {error} {value} nameEq keyEq protocol
  leftTrace rightTrace sameInputs leftCapital rightCapital leftUnique rightUnique leftRightGeneratedMatched =
    canonicalSupportOrdersFromTruth nameEq keyEq protocol leftTrace rightTrace
      (currentNameBijection (endpointRenaming sameInputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)
      (acceptedSupportedTruthForward name key world error value nameEq keyEq protocol leftTrace rightTrace sameInputs leftRightGeneratedMatched
        (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
        (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
        (replayDiscipline (chainReplayCapital (capitalPremises leftCapital)))
        (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))) leftUnique rightUnique)
      (acceptedSupportedTruthBackward name key world error value nameEq keyEq protocol leftTrace rightTrace sameInputs leftRightGeneratedMatched
        (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
        (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
        (replayDiscipline (chainReplayCapital (capitalPremises rightCapital)))
        (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))) leftUnique rightUnique)

||| Thm 73(2), lines 2356–2365: align the supported actors at the accepted
||| name bijection and select adjacent transpositions of incomparable episodes.
||| The certificate is in the common supported order; it does not prescribe a
||| literal-native trace or any transient external-root names.
public export
0 selectOperationalCanonicalPermutationSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  LicensedActorPermutation name (SupportedIncomparable nameEq keyEq leftFinal)
    (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming sameInputs)))
      (supportOrder (canonicalSchedule rightCapital)))
selectOperationalCanonicalPermutationSpike nameEq keyEq protocol leftTrace rightTrace
  sameInputs leftCapital rightCapital leftUnique rightUnique generatedMatched =
    selectSupportedCanonicalPermutation nameEq keyEq protocol leftTrace rightTrace
      sameInputs leftCapital rightCapital leftUnique rightUnique
      (canonicalSupportOrdersMatchSpike nameEq keyEq protocol leftTrace rightTrace
        sameInputs leftCapital rightCapital leftUnique rightUnique generatedMatched)

||| Honest revision-6 label: this is a static accepted-index interface test, not
||| a concrete reachable O19/O20 run.  It proves that the old full-path field is
||| absent while preserving the exact scanner-deleted birth and real path.
public export
record IntermediateVestigialStaticInterfaceRegression
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (rightTrace : Transitions initial rightFinal)
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace)
  (matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital))
  (lower, withdrawnMiddle, upper : name) where
  constructor MkIntermediateVestigialStaticInterfaceRegression
  pathThroughWithdrawnIntermediate : SupportPath nameEq leftFinal lower upper
  preciseWithdrawnBirth : RegistrationGeneration name
  0 preciseWithdrawnBirthCurrent : lookupCurrentGeneration @{nameEq}
    withdrawnMiddle (leftFinalGenerations (generatedRegistrationTree sameInputs)) =
      Just preciseWithdrawnBirth
  0 preciseWithdrawnBirthDeleted : Elem preciseWithdrawnBirth
    (leftDeletedGenerations (generatedRegistrationTree sameInputs))
  0 withdrawnIntermediateAbsentRight :
    lookupFiber @{nameEq} {key = key} {value = value} {world = world}
      {error = error}
      (renameForward (currentNameBijection (endpointRenaming sameInputs))
        withdrawnMiddle) (registry rightFinal) = Nothing
  0 withdrawnIntermediateNotAnActor :
    Elem withdrawnMiddle (supportOrder (canonicalSchedule leftCapital)) -> Void

public export
intermediateVestigialStaticInterfaceRegression :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace} ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  (lower, withdrawnMiddle, upper : name) ->
  SupportEdge nameEq leftFinal lower withdrawnMiddle ->
  SupportPath nameEq leftFinal withdrawnMiddle upper ->
  (leftVestigial : VestigialEndpointGeneration name key world error value nameEq
    keyEq (leftFinalGenerations (generatedRegistrationTree sameInputs))
      (leftDeletedGenerations (generatedRegistrationTree sameInputs))
      withdrawnMiddle leftFinal) ->
  lookupFiber @{nameEq} {key = key} {value = value} {world = world}
    {error = error}
    (renameForward (currentNameBijection (endpointRenaming sameInputs))
      withdrawnMiddle) (registry rightFinal) = Nothing ->
  IntermediateVestigialStaticInterfaceRegression name key world error value
    protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital rightCapital
      matching lower withdrawnMiddle upper
intermediateVestigialStaticInterfaceRegression matching lower withdrawnMiddle
  upper pathFirst pathRest leftVestigial rightAbsent =
    MkIntermediateVestigialStaticInterfaceRegression
      (SupportPathMore pathFirst pathRest)
      (vestigialGeneration leftVestigial)
      (vestigialGenerationCurrent leftVestigial)
      (vestigialBirthDiscarded leftVestigial)
      rightAbsent
      (\middleIn => case trans
        (sym (orderSound
          (supportLinearization (canonicalSchedule leftCapital))
          withdrawnMiddle middleIn))
        (vestigialUnsupported leftVestigial) of Refl impossible)

||| O20 packages the exact already-safe operational target with its endpoint
||| quotient and bridge.  Occurrence correspondence is derived structurally from
||| the sealed operational fold, not asserted from effect-generator capital.
public export
record PermutedCanonicalExecution
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (rightTrace : Transitions initial rightFinal)
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace)
  {matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)}
  (operational : CertifiedOperationalCanonicalPermutation name key world error
    value protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      rightCapital matching) where
  constructor MkPermutedCanonicalExecution
  composedPermutationEndpoint : RelationalReplayEndpoint name key world error
    value nameEq keyEq (canonicalFinal (canonicalSchedule leftCapital))
      (operationalTargetFinal operational)
  permutationSameExternalInputs : SameExternalOrchestration nameEq
    (canonicalTrace (canonicalSchedule leftCapital))
      (operationalTargetTrace operational)

||| O19's sealed fold already contains both fields of the replayed-execution
||| wrapper; no O20 endpoint comparison is needed for this assembly.
0 permutedCanonicalExecutionFromOperational :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace} ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  (operational : CertifiedOperationalCanonicalPermutation name key world error
    value protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      rightCapital matching) ->
  PermutedCanonicalExecution name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital operational
permutedCanonicalExecutionFromOperational nameEq keyEq operational =
  MkPermutedCanonicalExecution
    (operationalPermutationEndpoint nameEq keyEq
      (selectedPermutationRealized operational))
    (operationalPermutationSameExternalInputs nameEq
      (selectedPermutationRealized operational))

public export
0 permutationReplayCorrespondence :
  {operational : CertifiedOperationalCanonicalPermutation name key world error
    value protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      rightCapital matching} ->
  PermutedCanonicalExecution name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital operational ->
  RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital))
    (operationalTargetTrace operational)
permutationReplayCorrespondence {operational} execution =
  operationalPermutationReplayCorrespondence
    (selectedPermutationRealized operational)

public export
0 permutationOccurrenceCorrespondence :
  {operational : CertifiedOperationalCanonicalPermutation name key world error
    value protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      rightCapital matching} ->
  PermutedCanonicalExecution name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital operational ->
  ActionRegistrationReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital))
    (operationalTargetTrace operational)
permutationOccurrenceCorrespondence {operational} execution =
  operationalPermutationOccurrenceCorrespondence
    (selectedPermutationRealized operational)

public export
record CanonicalConvergenceResult
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (rightTrace : Transitions initial rightFinal)
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace)
  {matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)}
  (operational : CertifiedOperationalCanonicalPermutation name key world error
    value protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      rightCapital matching) where
  constructor MkCanonicalConvergenceResult
  permutedLeftExecution : PermutedCanonicalExecution name key world error value
    protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital rightCapital
      operational
  convergenceBridge : ReplayedCanonicalEndpointBridge name key world error value
    protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      (operationalTargetTrace operational)
      (permutationOccurrenceCorrespondence permutedLeftExecution) rightCapital

||| Exact final O20 assembly once the operational replay-to-right endpoint bridge
||| is available.  O19 already supplies the permuted execution wrapper.
0 canonicalConvergenceFromBridge :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace} ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  (operational : CertifiedOperationalCanonicalPermutation name key world error
    value protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      rightCapital matching) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol
    nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      (operationalTargetTrace operational)
      (permutationOccurrenceCorrespondence
        (permutedCanonicalExecutionFromOperational nameEq keyEq operational))
      rightCapital) ->
  CanonicalConvergenceResult name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital operational
canonicalConvergenceFromBridge nameEq keyEq operational bridge =
  MkCanonicalConvergenceResult
    (permutedCanonicalExecutionFromOperational nameEq keyEq operational) bridge

||| Thm 73(2), lines 2354–2365: compare the two canonical suffixes after
||| their shared orchestration prefix and alignment of fresh names. A
||| denotation of each suffix and the LOCAL episode laws are the premises;
||| neither a permuted native execution nor a final-state bridge is assumed.
public export
0 canonicalSchedulesConvergeSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 generatedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection inputs)) ->
  (semantics : CanonicalEpisodeSemantics name key world error value nameEq keyEq
    (currentNameBijection (endpointRenaming inputs)) (SupportedIncomparable nameEq keyEq leftFinal)) ->
  (leftCut, rightCut : SystemState name key value world error) ->
  (0 cutAgreement : SystemEquivalentByRenaming name key world error value nameEq keyEq
    (currentNameBijection (endpointRenaming inputs)) leftCut rightCut) ->
  (0 leftRun : runCanonicalEpisodes (leftEpisode semantics)
    (supportOrder (canonicalSchedule leftCapital)) (Just leftCut) =
      Just (canonicalFinal (canonicalSchedule leftCapital))) ->
  (0 rightRun : runCanonicalEpisodes (rightEpisode semantics)
    (supportOrder (canonicalSchedule rightCapital)) (Just rightCut) =
      Just (canonicalFinal (canonicalSchedule rightCapital))) ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq
    (currentNameBijection (endpointRenaming inputs))
    (canonicalFinal (canonicalSchedule leftCapital)) (canonicalFinal (canonicalSchedule rightCapital))
canonicalSchedulesConvergeSpike {name} {key} {world} {error} {value}
  nameEq keyEq protocol leftTrace rightTrace inputs leftCapital rightCapital leftUnique rightUnique generatedMatched
  semantics leftCut rightCut cutAgreement leftRun rightRun =
    reached (rewrite sym leftRun in rewrite sym rightRun in
      composeEpisodeObservations (canonicalCutThenRenamed nameEq keyEq renaming)
        (canonicalPermutationPreserves (canonicalCutEquivalence nameEq keyEq)
          (leftEpisode semantics) (episodeRespects semantics) (episodeDiamond semantics)
          (selectOperationalCanonicalPermutationSpike nameEq keyEq protocol leftTrace rightTrace inputs
            leftCapital rightCapital leftUnique rightUnique generatedMatched) (Just leftCut))
        (runCanonicalEpisodesTogether (leftEpisode semantics) (rightEpisode semantics)
          (renameBackward renaming) (episodeEquivariance semantics)
          (supportOrder (canonicalSchedule rightCapital)) (PartialDefined cutAgreement)))
  where
    renaming : NameBijection name
    renaming = currentNameBijection (endpointRenaming inputs)

    0 reached : {l, r : SystemState name key value world error} ->
      PartialRelated (SystemState name key value world error)
        (SystemEquivalentByRenaming name key world error value nameEq keyEq renaming) (Just l) (Just r) ->
      SystemEquivalentByRenaming name key world error value nameEq keyEq renaming l r
    reached (PartialDefined related) = related

public export
0 originalEndpointsConvergeSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  {operational : CertifiedOperationalCanonicalPermutation name key world error
    value protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      rightCapital matching} ->
  CanonicalConvergenceResult name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital operational ->
  (0 closingAligned : ClosingBirthMetadataAligned nameEq (expectedBridgeBijection sameInputs)
    leftTrace rightTrace
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital)))
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq
    keyEq (generatedRegistrationTree sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
originalEndpointsConvergeSpike nameEq keyEq protocol leftTrace rightTrace
  sameInputs leftCapital rightCapital leftUnique rightUnique leftRightGeneratedMatched convergence closingAligned =
    replayedCanonicalToOriginalEndpointSpike nameEq keyEq protocol leftTrace
      rightTrace sameInputs leftCapital rightCapital leftUnique rightUnique leftRightGeneratedMatched
      (acceptedDeletionScannerCapitalSpike nameEq keyEq protocol leftTrace
        rightTrace sameInputs leftCapital rightCapital)
      (operationalTargetTrace operational)
      (permutationReplayCorrespondence (permutedLeftExecution convergence))
      (composedPermutationEndpoint (permutedLeftExecution convergence))
      (permutationOccurrenceCorrespondence (permutedLeftExecution convergence))
      (convergenceBridge convergence) closingAligned

||| Once the two schedules and exact original endpoint bridge are available,
||| the accepted result is direct constructor assembly.
public export
0 confluenceResultFromCanonicalCapital :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq leftTrace) ->
  (rightSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq rightTrace) ->
  (equivalent : SystemEquivalentByRenamingModuloVestigial name key world error
    value nameEq keyEq (generatedRegistrationTree sameInputs)
      (currentNameBijection (endpointRenaming sameInputs))) ->
  ConfluenceResult name key world error value protocol nameEq keyEq leftTrace
    rightTrace (generatedGenerationBijection sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
confluenceResultFromCanonicalCapital nameEq keyEq protocol leftTrace rightTrace
  sameInputs leftSchedule rightSchedule equivalent =
    MkConfluenceResult leftSchedule rightSchedule
      (generatedRegistrationTree sameInputs)
      (endpointRenaming sameInputs) equivalent
