module DGamma.CP5ReachedPrunedControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignControlCore
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5ReachedPrunedFrame
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5NativeCanonicalDomain
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22MatchDomains
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23CurrentNativeFiber
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R25RetainedNotDiscarded
import DGamma.CP5L3R26ClosingCutDiscardMember
import DGamma.CP5L3R26DiscardAtCheckedSplit
import DGamma.CP5L3R39ClassifyExactBirth
import DGamma.CP5L3R39FrameRetainedBirthParent
import DGamma.CP5L3R39MatchedBirthParentCoordinates
import DGamma.CP5L3R41RootRetirementFromExternal
import DGamma.CP5MatchedBirthMetadataSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RootBirthCoverageSpike
import DGamma.CP5O20ChainCurrentDisappearanceSpike
import DGamma.CP5O20DiscardedBirthOriginSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5O20SupportedEndpointCapitalSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact same-name controls ensure a present original birth survives
||| when the generation authenticated for it cannot be a classified one.
0 reachedFrameUnclassifiedPresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (frame : ReachedPrunedFrame {protocol} {nameEq} {keyEq} trace) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry finalState) = Just cell ->
  (stamp : RegistrationGeneration name) -> CurrentGenerationBirth name key world error value trace actor stamp ->
  Not (DeletedGenerationClassification name key world error value nameEq trace stamp) ->
  ForeignRelatedFiberFound name key world error value nameEq actor (registry finalState) (registry (prunedFrameFinal frame)) cell
reachedFrameUnclassifiedPresent {nameEq} {finalState} frame unique actor cell found stamp birth notClassified =
  foreignControlLookupFound nameEq actor (registry finalState) (registry (prunedFrameFinal frame)) cell found
    (endpointControlsOutside (prunedFrameEndpoint frame) actor
      (\withdrawn => notClassified (reachedPrunedWithdrawalClassifies frame unique actor withdrawn stamp birth)))

||| The deletion endpoint and any later exact sorting frame both expose the
||| same current-stamp test. Canonical blocks are not used in this test.
0 reachedFrameCurrentRetained :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex trace index events ->
  (frame : ReachedPrunedFrame {protocol} {nameEq} {keyEq} trace) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry (prunedFrameFinal frame)) = Just cell ->
  (stamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} actor (indexedLiveGenerations index) = Just stamp,
     Not (Elem stamp (indexedDeletedGenerations index))))
reachedFrameCurrentRetained {name} {key} {world} {error} {value} nameEq keyEq protocol {finalState}
    trace {index} {events} scan frame actor cell present =
  case foreignControlLookupFound nameEq actor (registry (prunedFrameFinal frame)) (registry finalState) cell present
    (fiberControlMaybeSymmetric (endpointControlsOutside (prunedFrameEndpoint frame) actor
      (canonicalPresentOutsideWithdrawals name key world error value nameEq keyEq finalState
        (prunedFrameFinal frame) (prunedFrameEndpoint frame) actor cell present))) of
    MkForeignRelatedFiberFound origin found _ => case l3r23NativeGenerationProjection scan of
      (last ** indexed) => case currentDomainFromEmptyScan name key world error value nameEq keyEq trace last
        (indexedLiveGenerations index) indexed (pruneAligned (prunedFramePhysical frame))
        (pruneEmpty0 (prunedFramePhysical frame)) actor origin found of
        (stamp ** live) => (stamp ** (live, \member => absurd (trans (sym present)
          (replace {p = \owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner
            (registry (prunedFrameFinal frame)) = Nothing}
            (cong generationName (currentBirthStampExact (currentBirthFromGenerationScan name key world error value
              nameEq trace last (indexedLiveGenerations index) indexed actor stamp live)))
            (prunedFrameClassifiedAbsent frame stamp
              (o20DiscardedOriginClassified name key world error value nameEq trace stamp
                (o20NativeDiscardedOrigin name key world error value nameEq Z emptyRegistrationIndex
                  trace index events scan stamp member)))))))

||| A non-discarded generated birth is represented in the native retained
||| word at its exact ordinal, not merely by an event of the same raw name.
0 reachedRetainedEvent :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : O20NativeActivationScan nameEq Z emptyRegistrationIndex trace index events) ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component trace) ->
  Not (Elem (registrationGeneration birth) (indexedDeletedGenerations index)) ->
  (event : RegistrationEvent name key world error value **
    (Elem event events, eventChild event = actor, eventParent event = parent,
     eventComponent event = component, eventChildGeneration event = registrationGeneration birth))
reachedRetainedEvent scan birth retained = case l3r39ClassifyExactBirth scan birth of
  Left member => member
  Right closed => absurd (retained (l3r26ClosingCutDiscardMember scan closed))

||| A root's actual insertion excludes a classified generated birth at its
||| current stamp. Raw uniqueness applies to the two real Insert occurrences.
0 reachedRootRejectsClassification :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  {stamp : RegistrationGeneration name} -> (component : Component key value world error) ->
  LocatedActionOccurrence (OInsert (generationName stamp) Root component) trace ->
  Not (DeletedGenerationClassification name key world error value nameEq trace stamp)
reachedRootRejectsClassification {name} {key} {world} {error} {value} nameEq keyEq {trace} unique {stamp} component root classified =
  case l3r1ClassifiedInsertOccurrence classified of
    (child ** _) => case cong fst (uniqueRawBirthMetadata name key world error value nameEq keyEq trace unique
      (generationName stamp) Root (ChildOf (deletedParent classified)) component (deletedComponent classified) root child) of
      Refl impossible

||| A mapped current generation is retained when the source current birth is
||| retained: explicitly matched roots cannot be generated, and the retained
||| generated word matches only other retained events. The direction is
||| abstract here so the same proof consumes either half of the accepted scan.
0 reachedMappedCurrentNotClosing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {indexL, indexR : RegistrationIndexState name} ->
  {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex left indexL eventsL ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex right indexR eventsR ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (image : RegistrationGeneration name -> RegistrationGeneration name) ->
  ((event : RegistrationEvent name key world error value) -> Elem event eventsL ->
    (peer : RegistrationEvent name key world error value **
      (Elem peer eventsR, image (eventChildGeneration event) = eventChildGeneration peer))) ->
  ((root : name) -> (component : Component key value world error) ->
    LocatedActionOccurrence (OInsert root Root component) left ->
    LocatedActionOccurrence (OInsert root Root component) right) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert actor parent component) left) ->
  (from, to : RegistrationGeneration name) ->
  from = MkRegistrationGeneration actor (locatedActionOrdinal birth) ->
  image from = to -> (parent = Root -> actor = generationName to) ->
  Not (Elem from (indexedDeletedGenerations indexL)) ->
  Not (DeletedGenerationClassification name key world error value nameEq right to)
reachedMappedCurrentNotClosing nameEq keyEq {right} _ _ unique image eventPeer rootPeer actor Root component birth from to _ _ sameName _ closed =
  reachedRootRejectsClassification nameEq keyEq unique component
    (replace {p = \n => LocatedActionOccurrence (OInsert n Root component) right}
      (sameName Refl) (rootPeer actor component birth)) closed
reachedMappedCurrentNotClosing {name} {key} {world} {error} {value} nameEq keyEq {left} {right} {indexL} {indexR} {eventsR} scanL scanR _ image eventPeer _ actor (ChildOf parent) component
    (MkLocatedActionOccurrence before afterState earlier edge later shape split) from to born mapped _ retained closed =
  case reachedRetainedEvent scanL (MkLocatedGeneratedRegistration before afterState earlier edge later shape split)
      (\discarded => retained (replace {p = \stamp => Elem stamp (indexedDeletedGenerations indexL)} (sym born) discarded)) of
    (event ** (member, _, _, _, stamp)) => case eventPeer event member of
      (peer ** (peerMember, peerStamp)) => l3r25RetainedNotDiscarded scanR peer peerMember
        (replace {p = \stamp => Elem stamp (indexedDeletedGenerations indexR)}
          (trans (sym mapped) (trans (cong image (trans born (sym stamp))) peerStamp))
          (nativeClosingMember closed))
  where
    0 nativeClosingMember : DeletedGenerationClassification name key world error value nameEq right to ->
      Elem to (indexedDeletedGenerations indexR)
    nativeClosingMember (MkDeletedGenerationClassification owner program
        (MkLocatedGeneratedRegistration _ _ prior inserted suffix inserts decomposes) exact closes) =
      replace {p = \stamp => Elem stamp (indexedDeletedGenerations indexR)} exact
        (l3r26DiscardAtCheckedSplit prior inserted suffix (generationName to) owner program inserts closes
          (replace {p = \tape => O20NativeActivationScan nameEq Z emptyRegistrationIndex tape indexR eventsR}
            (sym decomposes) scanR))

||| Reduced or sorted endpoint presence is preserved by the accepted current image, including
||| for never activated and retired-but-retained entries. The actual original
||| peer and exact birth are read before excluding its withdrawal.
export
0 reachedFramePresentForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (capitalL : ReachedPrunedFrame {protocol} {nameEq} {keyEq} left) ->
  (capitalR : ReachedPrunedFrame {protocol} {nameEq} {keyEq} right) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry (prunedFrameFinal capitalL)) = Just cell ->
  (peer : Fiber name key value world error **
    lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
      (registry (prunedFrameFinal capitalR)) = Just peer)
reachedFramePresentForward {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
    {left} {right} {finalL} {finalR} inputs capitalL capitalR uniqueL uniqueR actor cell present =
  case reachedFrameCurrentRetained nameEq keyEq protocol left (nativeLeft scans) capitalL actor cell present of
    (stamp ** (live, retained)) => case leftCurrentGenerationMapped (endpointRenaming inputs) actor stamp live of
      Left packet => absurd (retained (replace {p = \generation => Elem generation (leftDeletedGenerations (generatedRegistrationTree inputs))}
        (justInjective (trans (sym (vestigialGenerationCurrent packet)) live)) (vestigialBirthDiscarded packet)))
      Right (other ** (mapped, otherLive)) =>
        case l3r23CurrentNativeFiber (nativeLeft scans) (pruneAligned (prunedFramePhysical capitalL)) actor stamp live of
          (origin ** found) => case acceptedLeftEndpointMetadataBirth name key world error value nameEq keyEq left right
            (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
            (pruneAligned (prunedFramePhysical capitalL)) (pruneEmpty0 (prunedFramePhysical capitalL))
            uniqueL actor stamp live origin found of
            (birth ** exact) => case l3r23CurrentNativeFiber (nativeRight scans)
              (pruneAligned (prunedFramePhysical capitalR))
              (renameForward (currentNameBijection (endpointRenaming inputs)) actor) other otherLive of
              (opposite ** oppositeFound) => finish stamp other retained mapped otherLive origin found birth exact opposite oppositeFound
  where
    0 scans : L3R22PairedNativeScan nameEq (generatedGenerationBijection inputs)
      Z emptyRegistrationIndex left (leftFinalIndex (generatedRegistrationTree inputs))
      Z emptyRegistrationIndex right (rightFinalIndex (generatedRegistrationTree inputs)) [] []
    scans = l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))

    0 matchEvent : (event : RegistrationEvent name key world error value) -> Elem event (leftEvents scans) ->
      (peer : RegistrationEvent name key world error value **
        (Elem peer (rightEvents scans), generationForward (generatedGenerationBijection inputs) (eventChildGeneration event) = eventChildGeneration peer))
    matchEvent event member = case matchForward (domains scans) event (Right member) of
      (peer ** (Left unqueued, _)) => absurd unqueued
      (peer ** (Right peerMember, matched)) => (peer ** (peerMember, matchedChildGeneration matched))

    0 sharedRoot : (root : name) -> (component : Component key value world error) ->
      LocatedActionOccurrence (OInsert root Root component) left -> LocatedActionOccurrence (OInsert root Root component) right
    sharedRoot root component birth = rootBirthForwardObserved name key world error value
      (generatedGenerationBijection inputs) Z Z left right (externalRootGenerationsCoupled inputs)
      root component (locatedActionOrdinal birth) (rawClosingActionAtLocated name key world error value left _ birth)

    0 finish : (stamp, other : RegistrationGeneration name) -> Not (Elem stamp (leftDeletedGenerations (generatedRegistrationTree inputs))) ->
      generationForward (generatedGenerationBijection inputs) stamp = other ->
      (live : lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (rightFinalGenerations (generatedRegistrationTree inputs)) = Just other) ->
      (origin : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry finalL) = Just origin ->
      (birth : LocatedActionOccurrence (OInsert actor (fiberParent origin) (fiberComponent origin)) left) ->
      stamp = MkRegistrationGeneration actor (locatedActionOrdinal birth) ->
      (opposite : Fiber name key value world error) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR) = Just opposite ->
      (peer : Fiber name key value world error **
        lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
          (registry (prunedFrameFinal capitalR)) = Just peer)
    finish stamp other retained mapped live origin found birth exact opposite oppositeFound =
      case reachedFrameUnclassifiedPresent capitalR uniqueR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        opposite oppositeFound other (acceptedRightCurrentBirth name key world error value nameEq left right
          (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) other live)
        (reachedMappedCurrentNotClosing nameEq keyEq (nativeLeft scans) (nativeRight scans) uniqueR
          (generationForward (generatedGenerationBijection inputs)) matchEvent sharedRoot actor (fiberParent origin) (fiberComponent origin)
          birth stamp other exact mapped
          (\isRoot => trans (sym (leftLiveRootFixed (endpointRenaming inputs) actor origin found isRoot))
            (sym (cong generationName (currentBirthStampExact (acceptedRightCurrentBirth name key world error value nameEq left right
              (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
              (renameForward (currentNameBijection (endpointRenaming inputs)) actor) other live))))) retained) of
        MkForeignRelatedFiberFound peer peerFound _ => (peer ** peerFound)

||| The same retention criterion reflects endpoint presence at the raw preimage.
export
0 reachedFramePresentBackward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (capitalL : ReachedPrunedFrame {protocol} {nameEq} {keyEq} left) ->
  (capitalR : ReachedPrunedFrame {protocol} {nameEq} {keyEq} right) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry (prunedFrameFinal capitalR)) = Just cell ->
  (peer : Fiber name key value world error **
    lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
      (registry (prunedFrameFinal capitalL)) = Just peer)
reachedFramePresentBackward {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
    {left} {right} {finalL} {finalR} inputs capitalL capitalR uniqueL uniqueR actor cell present =
  case reachedFrameCurrentRetained nameEq keyEq protocol right (nativeRight scans) capitalR actor cell present of
    (stamp ** (live, retained)) => case rightCurrentGenerationMapped (endpointRenaming inputs) actor stamp live of
      Left packet => absurd (retained (replace {p = \generation => Elem generation (rightDeletedGenerations (generatedRegistrationTree inputs))}
        (justInjective (trans (sym (vestigialGenerationCurrent packet)) live)) (vestigialBirthDiscarded packet)))
      Right (other ** (mapped, otherLive)) =>
        case l3r23CurrentNativeFiber (nativeRight scans) (pruneAligned (prunedFramePhysical capitalR)) actor stamp live of
          (origin ** found) => case acceptedRightEndpointMetadataBirth name key world error value nameEq keyEq left right
            (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
            (pruneAligned (prunedFramePhysical capitalR)) (pruneEmpty0 (prunedFramePhysical capitalR))
            uniqueR actor stamp live origin found of
            (birth ** exact) => case l3r23CurrentNativeFiber (nativeLeft scans)
              (pruneAligned (prunedFramePhysical capitalL))
              (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) other otherLive of
              (opposite ** oppositeFound) => finish stamp other retained mapped otherLive origin found birth exact opposite oppositeFound
  where
    0 scans : L3R22PairedNativeScan nameEq (generatedGenerationBijection inputs)
      Z emptyRegistrationIndex left (leftFinalIndex (generatedRegistrationTree inputs))
      Z emptyRegistrationIndex right (rightFinalIndex (generatedRegistrationTree inputs)) [] []
    scans = l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))

    0 matchEvent : (event : RegistrationEvent name key world error value) -> Elem event (rightEvents scans) ->
      (peer : RegistrationEvent name key world error value **
        (Elem peer (leftEvents scans), generationBackward (generatedGenerationBijection inputs) (eventChildGeneration event) = eventChildGeneration peer))
    matchEvent event member = case matchBackward (domains scans) event (Right member) of
      (peer ** (Left unqueued, _)) => absurd unqueued
      (peer ** (Right peerMember, matched)) => (peer ** (peerMember, trans (sym (cong (generationBackward (generatedGenerationBijection inputs)) (matchedChildGeneration matched)))
        (generationLeftInverse (generatedGenerationBijection inputs) (eventChildGeneration peer))))

    0 sharedRoot : (root : name) -> (component : Component key value world error) ->
      LocatedActionOccurrence (OInsert root Root component) right -> LocatedActionOccurrence (OInsert root Root component) left
    sharedRoot root component birth = rootBirthBackwardObserved name key world error value
      (generatedGenerationBijection inputs) Z Z left right (externalRootGenerationsCoupled inputs)
      root component (locatedActionOrdinal birth) (rawClosingActionAtLocated name key world error value right _ birth)

    0 finish : (stamp, other : RegistrationGeneration name) -> Not (Elem stamp (rightDeletedGenerations (generatedRegistrationTree inputs))) ->
      generationBackward (generatedGenerationBijection inputs) stamp = other ->
      (live : lookupCurrentGeneration @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
        (leftFinalGenerations (generatedRegistrationTree inputs)) = Just other) ->
      (origin : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry finalR) = Just origin ->
      (birth : LocatedActionOccurrence (OInsert actor (fiberParent origin) (fiberComponent origin)) right) ->
      stamp = MkRegistrationGeneration actor (locatedActionOrdinal birth) ->
      (opposite : Fiber name key value world error) ->
      lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalL) = Just opposite ->
      (peer : Fiber name key value world error **
        lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
          (registry (prunedFrameFinal capitalL)) = Just peer)
    finish stamp other retained mapped live origin found birth exact opposite oppositeFound =
      case reachedFrameUnclassifiedPresent capitalL uniqueL (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
        opposite oppositeFound other (acceptedLeftCurrentBirth name key world error value nameEq left right
          (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
          (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) other live)
        (reachedMappedCurrentNotClosing nameEq keyEq (nativeRight scans) (nativeLeft scans) uniqueL
          (generationBackward (generatedGenerationBijection inputs)) matchEvent sharedRoot actor (fiberParent origin) (fiberComponent origin)
          birth stamp other exact mapped
          (\isRoot => trans (sym (rightLiveRootFixed (endpointRenaming inputs) actor origin found isRoot))
            (sym (cong generationName (currentBirthStampExact (acceptedLeftCurrentBirth name key world error value nameEq left right
              (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
              (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) other live))))) retained) of
        MkForeignRelatedFiberFound peer peerFound _ => (peer ** peerFound)

||| Retirement travels with the actual current child generation. Order-free A9's kind
||| test excludes substituting a Remove when transporting a retired bit.
0 reachedOriginalGeneratedRetirement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) -> ReachedPruneInputs protocol inputs ->
  (actorL, actorR : name) -> (stampL, stampR : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value left actorL stampL ->
  CurrentGenerationBirth name key world error value right actorR stampR ->
  generationForward (generatedGenerationBijection inputs) stampL = stampR ->
  (cellL : Fiber name key value world error) -> (cellR : Fiber name key value world error) ->
  lookupFiber @{nameEq} actorL (registry finalL) = Just cellL ->
  lookupFiber @{nameEq} actorR (registry finalR) = Just cellR ->
  (parentL, parentR : name) -> fiberParent cellL = ChildOf parentL -> fiberParent cellR = ChildOf parentR ->
  retired cellL = retired cellR
reachedOriginalGeneratedRetirement {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {right}
    inputs cap actorL actorR stampL stampR birthL birthR mapped cellL cellR foundL foundR parentL parentR ownsL ownsR =
  compare (retired cellL) (retired cellR) Refl Refl
  where
    0 toLeft : retired cellR = True -> LocatedActionOccurrence (ORetire actorL) left
    toLeft active = case generatedEndpointRetirementPacket name key world error value nameEq keyEq right
      (pruneAligned (pruneSourceR cap)) (pruneEmpty0 (pruneSourceR cap)) (pruneFresh (pruneSourceR cap))
      actorR parentR cellR foundR ownsR (retiredEndpointHasRetirement name key world error value nameEq keyEq right
        (pruneAligned (pruneSourceR cap)) (pruneEmpty0 (pruneSourceR cap)) actorR cellR foundR active) of
      (packet ** (actorExact, kind)) => generatedRetirementBackwardAtBirthsPaired name key world error value nameEq keyEq left right
        (generatedGenerationBijection inputs) (pruneA9 cap) (pruneFresh (pruneSourceR cap))
        actorL actorR stampL stampR birthL birthR mapped packet actorExact kind

    0 toRight : retired cellL = True -> LocatedActionOccurrence (ORetire actorR) right
    toRight active = case generatedEndpointRetirementPacket name key world error value nameEq keyEq left
      (pruneAligned (pruneSourceL cap)) (pruneEmpty0 (pruneSourceL cap)) (pruneFresh (pruneSourceL cap))
      actorL parentL cellL foundL ownsL (retiredEndpointHasRetirement name key world error value nameEq keyEq left
        (pruneAligned (pruneSourceL cap)) (pruneEmpty0 (pruneSourceL cap)) actorL cellL foundL active) of
      (packet ** (actorExact, kind)) => generatedRetirementForwardAtBirthsPaired name key world error value nameEq keyEq left right
        (generatedGenerationBijection inputs) (pruneA9 cap) (pruneFresh (pruneSourceL cap))
        actorL actorR stampL stampR birthL birthR
        (trans (cong (generationBackward (generatedGenerationBijection inputs)) (sym mapped))
          (generationLeftInverse (generatedGenerationBijection inputs) stampL)) packet actorExact kind

    0 compare : (a, b : Bool) -> retired cellL = a -> retired cellR = b -> retired cellL = retired cellR
    compare False False a b = trans a (sym b)
    compare True True a b = trans a (sym b)
    compare False True a b = absurd (nonretiredEndpointRejectsRetirement name key world error value nameEq keyEq left
      (pruneAligned (pruneSourceL cap)) (pruneEmpty0 (pruneSourceL cap)) (pruneFresh (pruneSourceL cap)) actorL cellL foundL a (toLeft b))
    compare True False a b = absurd (nonretiredEndpointRejectsRetirement name key world error value nameEq keyEq right
      (pruneAligned (pruneSourceR cap)) (pruneEmpty0 (pruneSourceR cap)) (pruneFresh (pruneSourceR cap)) actorR cellR foundR b (toRight a))

0 reachedRetainedEventName :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  {event : RegistrationEvent name key world error value} ->
  L3R22RetainedCut nameEq trace event -> generationName (eventChildGeneration event) = eventChild event
reachedRetainedEventName (MkL3R22RetainedCut _ (MkRegistrationIndexState _ _ _ _) _ _ _ _ _ _ indexed _) =
  cong (generationName . eventChildGeneration) indexed

||| Compare the actual original controls for a retained, current generated
||| birth. Unlike the closed-birth obligation on original discarded cells,
||| the retained event's matched component and parent generation are owned
||| by the accepted native scanner (Thm 73(2), lines 2354–2361).
0 reachedOriginalRetainedGenerated :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) -> ReachedPruneInputs protocol inputs ->
  ReachedOrdinaryPair nameEq (currentNameBijection (endpointRenaming inputs)) finalL finalR ->
  (scans : L3R22PairedNativeScan nameEq (generatedGenerationBijection inputs)
    Z emptyRegistrationIndex left (leftFinalIndex (generatedRegistrationTree inputs))
    Z emptyRegistrationIndex right (rightFinalIndex (generatedRegistrationTree inputs)) [] []) ->
  (actor, parent : name) -> (component : Component key value world error) ->
  (birth : LocatedGeneratedRegistration actor parent component left) ->
  (stampL, stampR : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stampL ->
  lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stampR ->
  generationForward (generatedGenerationBijection inputs) stampL = stampR ->
  stampL = registrationGeneration birth ->
  Not (Elem stampL (leftDeletedGenerations (generatedRegistrationTree inputs))) ->
  MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalL))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR))
reachedOriginalRetainedGenerated {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {right} {finalL} {finalR}
    inputs cap ordinary scans actor parent component birth stampL stampR liveL liveR image exact retained =
  case reachedRetainedEvent (nativeLeft scans) birth (\discarded => retained
      (replace {p = \stamp => Elem stamp (leftDeletedGenerations (generatedRegistrationTree inputs))} (sym exact) discarded)) of
    (eL ** (mL, nameL, _, _, atL)) => case matchForward (domains scans) eL (Right mL) of
      (_ ** (Left unqueued, _)) => absurd unqueued
      (eR ** (Right mR, matched)) => compare eL eR mL mR matched nameL (trans atL (sym exact))
        (trans (sym (matchedChildGeneration matched)) (trans (cong (generationForward (generatedGenerationBijection inputs))
          (trans atL (sym exact))) image)) (l3r22LocateRetainedCut (nativeLeft scans) eL mL)
        (l3r22LocateRetainedCut (nativeRight scans) eR mR)
  where
    0 birthL : CurrentGenerationBirth name key world error value left actor stampL
    birthL = acceptedLeftCurrentBirth name key world error value nameEq left right (generatedGenerationBijection inputs)
      (generatedRegistrationTree inputs) actor stampL liveL

    0 birthR : CurrentGenerationBirth name key world error value right
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stampR
    birthR = acceptedRightCurrentBirth name key world error value nameEq left right (generatedGenerationBijection inputs)
      (generatedRegistrationTree inputs) (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stampR liveR

    0 finish : (eL, eR : RegistrationEvent name key world error value) ->
      (nameL : eventChild eL = actor) ->
      (nameR : eventChild eR = renameForward (currentNameBijection (endpointRenaming inputs)) actor) ->
      renameForward (currentNameBijection (endpointRenaming inputs)) (eventParent eL) = eventParent eR ->
      eventComponent eL = eventComponent eR -> (cellL, cellR : Fiber name key value world error) ->
      lookupFiber @{nameEq} (eventChild eL) (registry finalL) = Just cellL ->
      lookupFiber @{nameEq} (eventChild eR) (registry finalR) = Just cellR ->
      fiberComponent cellL = eventComponent eL -> fiberComponent cellR = eventComponent eR ->
      fiberParent cellL = ChildOf (eventParent eL) -> fiberParent cellR = ChildOf (eventParent eR) ->
      MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalL))
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR))
    finish eL eR nameL nameR parentMapped programs cellL cellR foundL foundR compL compR pL pR =
      atLookups (replace {p = \child => lookupFiber @{nameEq} child (registry finalL) = Just cellL} nameL foundL)
        (replace {p = \child => lookupFiber @{nameEq} child (registry finalR) = Just cellR} nameR foundR)
      where
        0 parents : {a, b : Parent name} -> a = ChildOf (eventParent eL) -> b = ChildOf (eventParent eR) ->
          ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) a b
        parents Refl Refl = ChildrenRelated parentMapped

        0 atLookups : (observedL : lookupFiber @{nameEq} actor (registry finalL) = Just cellL) ->
          (observedR : lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
            (registry finalR) = Just cellR) ->
          MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
            (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalL))
            (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
              (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR))
        atLookups observedL observedR = rewrite observedL in rewrite observedR in RenamedPresent
          (ordinary actor cellL cellR observedL observedR (trans compL (trans programs (sym compR)))
            (parents pL pR) (reachedOriginalGeneratedRetirement inputs cap actor
              (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stampL stampR birthL birthR image
              cellL cellR observedL observedR (eventParent eL) (eventParent eR) pL pR))

    0 compare : (eL, eR : RegistrationEvent name key world error value) ->
      Elem eL (leftEvents scans) -> Elem eR (rightEvents scans) -> RegistrationEventMatch (generatedGenerationBijection inputs) eL eR ->
      eventChild eL = actor -> eventChildGeneration eL = stampL -> eventChildGeneration eR = stampR ->
      L3R22RetainedCut nameEq left eL -> L3R22RetainedCut nameEq right eR ->
      MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalL))
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR))
    compare eL eR mL mR matched nameL atL atR cutL cutR =
      let 0 nameR = trans (sym (reachedRetainedEventName cutR)) (trans (cong generationName atR) (cong generationName (currentBirthStampExact birthR))) in
      let 0 eventLiveL = trans (cong (\owner => lookupCurrentGeneration @{nameEq} owner (leftFinalGenerations (generatedRegistrationTree inputs))) nameL)
                          (trans liveL (cong Just (sym atL))) in
      let 0 eventLiveR = trans (cong (\owner => lookupCurrentGeneration @{nameEq} owner (rightFinalGenerations (generatedRegistrationTree inputs))) nameR)
                          (trans liveR (cong Just (sym atR))) in
      case l3r39FrameRetainedBirthParent (nativeLeft scans) (pruneAligned (pruneSourceL cap))
          cutL eventLiveL (leftMatchedActivation matched) (leftActivationPresent matched) of
        (cellL ** (foundL, compL, pL, _)) => case l3r39FrameRetainedBirthParent (nativeRight scans) (pruneAligned (pruneSourceR cap))
          cutR eventLiveR (rightMatchedActivation matched) (rightActivationPresent matched) of
          (cellR ** (foundR, compR, pR, _)) => finish eL eR nameL nameR
            (fst (l3r39MatchedBirthParentCoordinates (endpointRenaming inputs) scans (pruneAligned (pruneSourceL cap))
              (pruneAligned (pruneSourceR cap)) eL eR mL mR matched eventLiveL eventLiveR))
            (matchedComponent matched) cellL cellR foundL foundR compL compR pL pR

||| For a name retained after deletion, the corresponding
||| original rows are fully related. Roots use the literal input word;
||| generated fibers use the live pair of exact retained occurrences.
0 reachedFrameOriginalRetainedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) -> ReachedPruneInputs protocol inputs ->
  ReachedOrdinaryPair nameEq (currentNameBijection (endpointRenaming inputs)) finalL finalR ->
  (capitalL : ReachedPrunedFrame {protocol} {nameEq} {keyEq} left) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry (prunedFrameFinal capitalL)) = Just cell ->
  MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalL))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR))
reachedFrameOriginalRetainedControl {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
    {left} {right} {finalL} {finalR} inputs cap ordinary capitalL actor cell present =
  case reachedFrameCurrentRetained nameEq keyEq protocol left (nativeLeft scans) capitalL actor cell present of
    (stamp ** (live, retained)) => case leftCurrentGenerationMapped (endpointRenaming inputs) actor stamp live of
      Left packet => absurd (retained (replace {p = \generation => Elem generation (leftDeletedGenerations (generatedRegistrationTree inputs))}
        (justInjective (trans (sym (vestigialGenerationCurrent packet)) live)) (vestigialBirthDiscarded packet)))
      Right (other ** (mapped, otherLive)) =>
        case l3r23CurrentNativeFiber (nativeLeft scans) (pruneAligned (pruneSourceL cap)) actor stamp live of
          (origin ** found) => case acceptedLeftEndpointMetadataBirth name key world error value nameEq keyEq left right
            (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) (pruneAligned (pruneSourceL cap))
            (pruneEmpty0 (pruneSourceL cap)) (pruneFresh (pruneSourceL cap)) actor stamp live origin found of
            (birth ** exact) => compare stamp other live otherLive retained mapped origin found (fiberParent origin) Refl birth exact
  where
    0 scans : L3R22PairedNativeScan nameEq (generatedGenerationBijection inputs)
      Z emptyRegistrationIndex left (leftFinalIndex (generatedRegistrationTree inputs))
      Z emptyRegistrationIndex right (rightFinalIndex (generatedRegistrationTree inputs)) [] []
    scans = l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))

    0 rootControls : (origin, opposite : Fiber name key value world error) ->
      lookupFiber @{nameEq} actor (registry finalL) = Just origin ->
      (atImage : lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR) = Just opposite) ->
      (rootL : fiberParent origin = Root) -> (rootR : fiberParent opposite = Root) ->
      fiberComponent origin = fiberComponent opposite ->
      MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalL))
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR))
    rootControls origin opposite found atImage rootL rootR components =
      rewrite found in rewrite atImage in RenamedPresent (ordinary actor origin opposite found atImage components
        (roots rootL rootR)
        (l3r41RootRetirementFromExternal left right (sameExternalInputs inputs) (pruneEmpty0 (pruneSourceL cap))
          (pruneAligned (pruneSourceL cap)) (pruneAligned (pruneSourceR cap)) (pruneFresh (pruneSourceL cap)) (pruneFresh (pruneSourceR cap))
          actor origin found rootL opposite
          (replace {p = \n => lookupFiber @{nameEq} n (registry finalR) = Just opposite}
            (leftLiveRootFixed (endpointRenaming inputs) actor origin found rootL) atImage) rootR))
      where
        0 roots : {p, q : Parent name} -> p = Root -> q = Root -> ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) p q
        roots Refl Refl = RootsRelated

    0 compare : (stamp, other : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      (otherLive : lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (rightFinalGenerations (generatedRegistrationTree inputs)) = Just other) ->
      Not (Elem stamp (leftDeletedGenerations (generatedRegistrationTree inputs))) ->
      generationForward (generatedGenerationBijection inputs) stamp = other ->
      (origin : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry finalL) = Just origin ->
      (parent : Parent name) -> fiberParent origin = parent ->
      (birth : LocatedActionOccurrence (OInsert actor parent (fiberComponent origin)) left) ->
      stamp = MkRegistrationGeneration actor (locatedActionOrdinal birth) ->
      MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalL))
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry finalR))
    compare stamp other live otherLive retained mapped origin found Root root birth exact =
      case l3r23CurrentNativeFiber (nativeRight scans) (pruneAligned (pruneSourceR cap))
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) other otherLive of
        (opposite ** oppositeFound) => case acceptedRightEndpointMetadataBirth name key world error value nameEq keyEq left right
            (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) (pruneAligned (pruneSourceR cap))
            (pruneEmpty0 (pruneSourceR cap)) (pruneFresh (pruneSourceR cap))
            (renameForward (currentNameBijection (endpointRenaming inputs)) actor) other otherLive opposite oppositeFound of
          (peerBirth ** _) => case uniqueRawBirthMetadata name key world error value nameEq keyEq right (pruneFresh (pruneSourceR cap))
              (renameForward (currentNameBijection (endpointRenaming inputs)) actor) Root (fiberParent opposite)
              (fiberComponent origin) (fiberComponent opposite)
              (replace {p = \n => LocatedActionOccurrence (OInsert n Root (fiberComponent origin)) right}
                (sym (leftLiveRootFixed (endpointRenaming inputs) actor origin found root))
                (rootBirthForwardObserved name key world error value (generatedGenerationBijection inputs) Z Z left right
                  (externalRootGenerationsCoupled inputs) actor (fiberComponent origin) (locatedActionOrdinal birth)
                  (rawClosingActionAtLocated name key world error value left _ birth))) peerBirth of
            metadata => rootControls origin opposite found oppositeFound root (sym (cong fst metadata)) (cong snd metadata)
    compare stamp other live otherLive retained mapped origin found (ChildOf parent) _
        (MkLocatedActionOccurrence before afterState earlier edge later shape split) exact =
      reachedOriginalRetainedGenerated inputs cap ordinary scans actor parent (fiberComponent origin)
        (MkLocatedGeneratedRegistration before afterState earlier edge later shape split)
        stamp other live otherLive mapped exact retained

||| Exact all-name registry observation on the two actual endpoint frames.
||| No equality claim about discarded original controls is made.
export
0 reachedFrameControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) -> ReachedPruneInputs protocol inputs ->
  ReachedOrdinaryPair nameEq (currentNameBijection (endpointRenaming inputs)) finalL finalR ->
  (capitalL : ReachedPrunedFrame {protocol} {nameEq} {keyEq} left) ->
  (capitalR : ReachedPrunedFrame {protocol} {nameEq} {keyEq} right) ->
  (actor : name) ->
  MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry (prunedFrameFinal capitalL)))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry (prunedFrameFinal capitalR)))
reachedFrameControls {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalL} {finalR}
    inputs cap ordinary capitalL capitalR actor =
  leftCase (lookupFiber @{nameEq} actor (registry (prunedFrameFinal capitalL))) Refl
  where
    0 result : Type
    result = MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry (prunedFrameFinal capitalL)))
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry (prunedFrameFinal capitalR)))

    0 rightCase : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor
        (registry (prunedFrameFinal capitalL)) = Nothing ->
      (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (registry (prunedFrameFinal capitalR)) = seen -> result
    rightCase absent Nothing alsoAbsent = rewrite absent in rewrite alsoAbsent in RenamedAbsent
    rightCase absent (Just peer) peerFound = case reachedFramePresentBackward inputs capitalL capitalR
      (pruneFresh (pruneSourceL cap)) (pruneFresh (pruneSourceR cap)) (renameForward (currentNameBijection (endpointRenaming inputs)) actor) peer peerFound of
      (_ ** foundAtPreimage) => absurd (trans (sym absent) (trans (sym (cong (\owner => lookupFiber @{nameEq} owner
        (registry (prunedFrameFinal capitalL)))
        (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) actor))) foundAtPreimage))

    0 leftCase : (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry (prunedFrameFinal capitalL)) = seen -> result
    leftCase Nothing absent = rightCase absent (lookupFiber @{nameEq}
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry (prunedFrameFinal capitalR))) Refl
    leftCase (Just cell) found = case reachedFramePresentForward inputs capitalL capitalR
      (pruneFresh (pruneSourceL cap)) (pruneFresh (pruneSourceR cap)) actor cell found of
      (peer ** peerFound) => nativeControlTransport (currentNameBijection (endpointRenaming inputs))
        (fiberControlMaybeSymmetric (endpointControlsOutside (prunedFrameEndpoint capitalL) actor
          (canonicalPresentOutsideWithdrawals name key world error value nameEq keyEq finalL
            (prunedFrameFinal capitalL) (prunedFrameEndpoint capitalL) actor cell found)))
        (reachedFrameOriginalRetainedControl inputs cap ordinary capitalL actor cell found)
        (endpointControlsOutside (prunedFrameEndpoint capitalR)
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
          (canonicalPresentOutsideWithdrawals name key world error value nameEq keyEq finalR
            (prunedFrameFinal capitalR) (prunedFrameEndpoint capitalR)
            (renameForward (currentNameBijection (endpointRenaming inputs)) actor) peer peerFound))
