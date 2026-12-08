module DGamma.CP5R216OriginalRelease

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedDeletedOrchestration
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5SupportedBirthCoverageSpike
import DGamma.CP5MatchedBirthMetadataSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5R216NativeRelease
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover the actual owned source of a native removal at its indexed cut.
||| The raw evaluator result is projected from the aligned checked edge.
export
0 locatedRemoveSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> AlignedTransitions name key world error value nameEq keyEq trace ->
  (child : name) -> (hit : LocatedActionOccurrence (ORemove child) trace) ->
  RemoveSourceView name key world error value nameEq child (registry (actionBeforeState hit))
locatedRemoveSource {name} {key} {world} {error} {value} nameEq keyEq trace aligned child hit =
  observe (actionBeforeState hit) (transitionTag (locatedTransition hit)) (actionAfterState hit)
    (retirementAlignedLocatedRaw name key world error value nameEq keyEq trace aligned (ORemove child) hit)
  where
    0 observe : (state : SystemState name key value world error) -> (tag : RuleTag) -> (after : SystemState name key value world error) ->
      applyAction @{nameEq} @{keyEq} (ORemove child) state = Just (tag, after) ->
      RemoveSourceView name key world error value nameEq child (registry state)
    observe (MkSystemState ambient cells) tag after raw = removeSourceView nameEq keyEq child ambient cells tag after raw

export
0 alignedBeforePhysicalHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action trace) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  AlignedTransitions name key world error value nameEq keyEq (beforeActionOccurrence hit)
alignedBeforePhysicalHit {name} {key} {world} {error} {value} {nameEq} {keyEq} hit aligned =
  fst (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (actionOccurrenceDecomposition hit)) aligned))

0 asLocatedChildBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {child, owner : name} -> {component : Component key value world error} ->
  (located : LocatedActionOccurrence (OInsert child (ChildOf owner) component) trace) ->
  (birth : LocatedGeneratedRegistration child owner component trace ** registrationOrdinal birth = locatedActionOrdinal located)
asLocatedChildBirth (MkLocatedActionOccurrence before after prior step later exact split) =
  (MkLocatedGeneratedRegistration before after prior step later exact split ** Refl)

0 locateBirthAtGeneratedParent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {child, owner : name} -> {component : Component key value world error} -> {parent : Parent name} ->
  (located : LocatedActionOccurrence (OInsert child parent component) trace) -> parent = ChildOf owner ->
  (birth : LocatedGeneratedRegistration child owner component trace ** registrationOrdinal birth = locatedActionOrdinal located)
locateBirthAtGeneratedParent located Refl = asLocatedChildBirth located

||| Birth of this precise packet's current child generation, at the same
||| immutable parent and component as the actual pre-control source cell.
export
0 generatedControlBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace -> bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq trace) ->
  (birth : LocatedGeneratedRegistration (generatedActor packet) (generatedParent packet) (fiberComponent (generatedFiber packet)) trace **
    registrationGeneration birth = generatedCurrent packet)
generatedControlBirth {name} {key} {world} {error} {value} nameEq keyEq trace aligned empty unique packet =
  case currentBirthAtPrefixMetadata name key world error value nameEq keyEq trace
    (beforeActionOccurrence (generatedOccurrence packet)) (MoreTransitions (locatedTransition (generatedOccurrence packet)) (afterActionOccurrence (generatedOccurrence packet)))
    (actionOccurrenceDecomposition (generatedOccurrence packet)) (alignedBeforePhysicalHit (generatedOccurrence packet) aligned) empty unique
    (generatedActor packet) (generatedCurrent packet) (generatedPacketCurrentBirth name key world error value nameEq trace packet)
    (generatedFiber packet) (generatedFound packet) of
    (located ** stamped) => case locateBirthAtGeneratedParent located (generatedParentExact packet) of
      (birth ** ordinal) => (birth ** trans (cong (MkRegistrationGeneration (generatedActor packet)) ordinal) (sym stamped))

||| Original source metadata is determined by comparing its *own* current
||| birth against an independently located original child insertion. This
||| does not identify the two dependent occurrence or lookup proof tokens.
export
0 removalAtKnownChildBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace -> bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  (child, owner : name) -> (component : Component key value world error) ->
  (hit : LocatedActionOccurrence (ORemove child) trace) ->
  (birth : LocatedGeneratedRegistration child owner component trace) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq trace **
    (generatedRemoval packet = True, generatedActor packet = child, generatedParent packet = owner,
     fiberComponent (generatedFiber packet) = component,
     locatedActionOrdinal (generatedOccurrence packet) = locatedActionOrdinal hit,
     generatedCurrent packet = registrationGeneration birth))
removalAtKnownChildBirth {name} {key} {world} {error} {value} nameEq keyEq trace aligned empty unique child owner component hit birth =
  case locatedRemoveSource nameEq keyEq trace aligned child hit of
    MkRemoveSourceView fiber found guard leaf =>
      case uniqueRawBirthMetadata name key world error value nameEq keyEq trace unique child (fiberParent fiber) (ChildOf owner)
        (fiberComponent fiber) component
        (rawMetadataBirthAtPrefix name key world error value nameEq keyEq trace (beforeActionOccurrence hit)
          (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)) (actionOccurrenceDecomposition hit)
          (alignedBeforePhysicalHit hit aligned) empty child fiber found)
        (generatedRegistrationActionOccurrence birth) of
        metadata => case releasePacketFromSource nameEq keyEq trace aligned empty child owner fiber hit found (cong fst metadata) of
          (packet ** (kind, actorExact, ownerExact, fiberExact, ordinal)) => (packet **
            (kind, actorExact, ownerExact, trans (cong fiberComponent fiberExact) (cong snd metadata), ordinal,
             generatedPacketMatchesCurrentBirth name key world error value nameEq keyEq trace unique packet child actorExact (registrationGeneration birth)
               (MkCurrentGenerationBirth (ChildOf owner) component (generatedRegistrationActionOccurrence birth) Refl)))

export
0 packetRemoveOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq trace) -> generatedRemoval packet = True ->
  (hit : LocatedActionOccurrence (ORemove (generatedActor packet)) trace **
    (locatedActionOrdinal hit = locatedActionOrdinal (generatedOccurrence packet),
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition (generatedOccurrence packet))))
packetRemoveOccurrence (MkLocatedGeneratedOrchestration child True hit fiber parent found parentExact ordinal live scan stamp current) Refl =
  (hit ** (Refl, Refl))
packetRemoveOccurrence (MkLocatedGeneratedOrchestration child False hit fiber parent found parentExact ordinal live scan stamp current) Refl impossible

||| Backwards transport relates real control and birth occurrences, not
||| final registries. It says nothing about monotonicity of the origin map.
public export
record OriginalReleaseTransport
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name)
  {first, sourceLast, replayLast : SystemState name key value world error}
  {source : Transitions first sourceLast} {replay : Transitions first replayLast}
  (map : ActionRegistrationReplayCorrespondence name key world error value source replay)
  (replayed : LocatedGeneratedOrchestration name key world error value nameEq replay) where
  constructor MkOriginalReleaseTransport
  0 replayRemoveHit : LocatedActionOccurrence (ORemove (generatedActor replayed)) replay
  0 replayRemoveAt : locatedActionOrdinal replayRemoveHit = locatedActionOrdinal (generatedOccurrence replayed)
  0 replayRemoveTag : transitionTag (locatedTransition replayRemoveHit) = transitionTag (locatedTransition (generatedOccurrence replayed))
  0 replayChildBirth : LocatedGeneratedRegistration (generatedActor replayed) (generatedParent replayed) (fiberComponent (generatedFiber replayed)) replay
  0 replayBirthCurrent : registrationGeneration replayChildBirth = generatedCurrent replayed
  0 originalReleasePacket : LocatedGeneratedOrchestration name key world error value nameEq source
  0 originalReleaseKind : generatedRemoval originalReleasePacket = True
  0 originalReleaseChild : generatedActor originalReleasePacket = generatedActor replayed
  0 originalReleaseOwner : generatedParent originalReleasePacket = generatedParent replayed
  0 originalReleaseComponent : fiberComponent (generatedFiber originalReleasePacket) = fiberComponent (generatedFiber replayed)
  0 originalReleaseAt : locatedActionOrdinal (generatedOccurrence originalReleasePacket) = locatedActionOrdinal (replayActionOrigin map replayRemoveHit)
  0 originalBirthCurrent : generatedCurrent originalReleasePacket = registrationGeneration (replayGeneratedRegistrationOrigin map replayChildBirth)

export
0 transportReleaseToOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, sourceLast, replayLast : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (replay : Transitions first replayLast) ->
  AlignedTransitions name key world error value nameEq keyEq source -> AlignedTransitions name key world error value nameEq keyEq replay ->
  bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq replay ->
  (map : ActionRegistrationReplayCorrespondence name key world error value source replay) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq replay) -> generatedRemoval packet = True ->
  OriginalReleaseTransport name key world error value nameEq map packet
transportReleaseToOriginal {name} {key} {world} {error} {value} nameEq keyEq source replay aligned replayAligned empty unique replayUnique map packet removal =
  case packetRemoveOccurrence packet removal of
    (hit ** (ordinal, tag)) => case generatedControlBirth nameEq keyEq replay replayAligned empty replayUnique packet of
      (birth ** stamped) => case removalAtKnownChildBirth nameEq keyEq source aligned empty unique
        (generatedActor packet) (generatedParent packet) (fiberComponent (generatedFiber packet))
        (replayActionOrigin map hit) (replayGeneratedRegistrationOrigin map birth) of
        (original ** (kind, child, owner, component, originalAt, originalStamp)) =>
          MkOriginalReleaseTransport hit ordinal tag birth stamped original kind child owner component originalAt originalStamp

||| Derive target alignment and uniqueness from the actual deletion and sort
||| stored in the capital. The old CrossTrace module is not a dependency.
export
0 releaseCapitalTargetFacts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (AlignedTransitions name key world error value nameEq keyEq (canonicalTrace (canonicalSchedule capital)),
   UniqueRawNameInsertions name key world error value nameEq keyEq (canonicalTrace (canonicalSchedule capital)))
releaseCapitalTargetFacts {name} {key} {world} {error} {value} nameEq keyEq protocol
  (MkIndependentCanonicalSchedule premises reduction ordering sorted supportTransport accounting _ Refl classified) unique =
  (replayAligned (sortedPremises sorted),
   uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq (sortingAdjacentDerivation sorted)
     (uniqueInsertionsAfterReduction name key world error value nameEq keyEq protocol reduction unique))

||| Original-side transport for any actual accepted canonical capital.
||| Alignment and target uniqueness are derived, not additional hypotheses.
export
0 canonicalReleaseToOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq (canonicalTrace (canonicalSchedule capital))) ->
  generatedRemoval packet = True ->
  OriginalReleaseTransport name key world error value nameEq (canonicalOccurrenceCorrespondence capital) packet
canonicalReleaseToOriginal nameEq keyEq protocol source capital unique packet removal =
  case releaseCapitalTargetFacts nameEq keyEq protocol capital unique of
    (aligned, targetUnique) => transportReleaseToOriginal nameEq keyEq source (canonicalTrace (canonicalSchedule capital))
      (replayAligned (chainReplayCapital (capitalPremises capital))) aligned (replayInitialEmpty (chainReplayCapital (capitalPremises capital)))
      unique targetUnique (canonicalOccurrenceCorrespondence capital) packet removal

||| Parent and component of an A9 packet agree with the scanner event only
||| after both are tied to the same unique child birth in THIS original.
export
0 packetEventMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace -> bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq trace) ->
  (event : RegistrationEvent name key world error value) -> ScannedRegistrationBirth name key world error value Z trace event ->
  generatedActor packet = eventChild event ->
  (generatedParent packet = eventParent event,
   fiberComponent (generatedFiber packet) = eventComponent event,
   generatedCurrent packet = eventChildGeneration event)
packetEventMetadata {name} {key} {world} {error} {value} nameEq keyEq trace aligned empty unique packet event scanned child =
  case generatedControlBirth nameEq keyEq trace aligned empty unique packet of
    (birth ** stamped) => case uniqueRawBirthMetadata name key world error value nameEq keyEq trace unique
      (eventChild event) (ChildOf (generatedParent packet)) (ChildOf (eventParent event))
      (fiberComponent (generatedFiber packet)) (eventComponent event)
      (replace {p = \actor => LocatedActionOccurrence (OInsert actor (ChildOf (generatedParent packet)) (fiberComponent (generatedFiber packet))) trace}
        child (generatedRegistrationActionOccurrence birth)) (scannedLocatedBirth scanned) of
      metadata => (childOfEq (cong fst metadata), cong snd metadata,
        currentBirthMatchesScannedEvent name key world error value nameEq keyEq trace unique event scanned (generatedCurrent packet)
          (replace {p = \actor => CurrentGenerationBirth name key world error value trace actor (generatedCurrent packet)} child
            (generatedPacketCurrentBirth name key world error value nameEq trace packet)))
  where
    0 childOfEq : {p, q : name} -> (the (Parent name) (ChildOf p)) = ChildOf q -> p = q
    childOfEq Refl = Refl

0 scannedEventActorAtStamp :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq trace) ->
  (event : RegistrationEvent name key world error value) -> ScannedRegistrationBirth name key world error value Z trace event ->
  generatedCurrent packet = eventChildGeneration event -> generatedActor packet = eventChild event
scannedEventActorAtStamp {name} {key} {world} {error} {value} nameEq trace packet event scanned stamp =
  trans (sym (cong generationName (currentBirthStampExact (generatedPacketCurrentBirth name key world error value nameEq trace packet))))
    (trans (cong generationName stamp) (cong generationName (scannedBirthStampExact scanned)))

||| No parent identification occurs in the discard alternative: only the
||| retained scanner branch owns a paired event and parent-generation law.
public export
record OriginalReleaseBirthMatch
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name) (keyEq : DecEq key)
  {first, leftLast, rightLast : SystemState name key value world error}
  {left : Transitions first leftLast} {right : Transitions first rightLast}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right)
  (leftPacket : LocatedGeneratedOrchestration name key world error value nameEq left)
  (rightPacket : LocatedGeneratedOrchestration name key world error value nameEq right) where
  constructor MkOriginalReleaseBirthMatch
  0 retainedLeftBirthEvent : RegistrationEvent name key world error value
  0 retainedRightBirthEvent : RegistrationEvent name key world error value
  0 retainedLeftBirthMember : Elem retainedLeftBirthEvent
    (leftScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right
      (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)))
  0 retainedRightBirthMember : Elem retainedRightBirthEvent
    (rightScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right
      (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)))
  0 retainedReleaseMatch : RegistrationEventMatch (generatedGenerationBijection inputs) retainedLeftBirthEvent retainedRightBirthEvent
  0 retainedLeftParentBirth : CurrentGenerationBirth name key world error value left (eventParent retainedLeftBirthEvent)
    (activationParentGeneration (leftMatchedActivation retainedReleaseMatch))
  0 retainedRightParentBirth : CurrentGenerationBirth name key world error value right (eventParent retainedRightBirthEvent)
    (activationParentGeneration (rightMatchedActivation retainedReleaseMatch))
  0 originalLeftReleaseParent : generatedParent leftPacket = eventParent retainedLeftBirthEvent
  0 originalRightReleaseParent : generatedParent rightPacket = eventParent retainedRightBirthEvent
  0 originalMatchedReleaseComponent : fiberComponent (generatedFiber leftPacket) = fiberComponent (generatedFiber rightPacket)
  0 originalLeftChildStamp : generatedCurrent leftPacket = eventChildGeneration retainedLeftBirthEvent
  0 originalRightChildStamp : generatedCurrent rightPacket = eventChildGeneration retainedRightBirthEvent

0 matchRetainedOriginalRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  (left : Transitions first leftLast) -> (right : Transitions first rightLast) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right -> bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left -> UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  (event : RegistrationEvent name key world error value) ->
  (scanner : AuthenticatedRegistrationMatching name key world error value (generatedGenerationBijection inputs) left right) ->
  scanner = acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right (generatedGenerationBijection inputs) (generatedRegistrationTree inputs) ->
  Elem event (leftScannedEvents scanner) -> generatedActor packet = eventChild event ->
  OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet)
matchRetainedOriginalRelease {name} {key} {world} {error} {value}
  nameEq keyEq left right inputs a9 alignedLeft alignedRight empty uniqueLeft uniqueRight packet event _ Refl leftMember child =
    case matchedEventForward (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right
      (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)) event leftMember of
      (opposite ** (rightMember, matches)) =>
        case packetEventMetadata nameEq keyEq left alignedLeft empty uniqueLeft packet event
          (leftScannedBirths (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right
            (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)) event leftMember) child of
          (leftParent, leftComponent, leftStamp) =>
            authenticateRight opposite rightMember matches leftParent leftComponent leftStamp
  where
    0 authenticateRight : (opposite : RegistrationEvent name key world error value) ->
      (rightMember : Elem opposite (rightScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right
        (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)))) ->
      (matches : RegistrationEventMatch (generatedGenerationBijection inputs) event opposite) ->
      generatedParent packet = eventParent event -> fiberComponent (generatedFiber packet) = eventComponent event ->
      generatedCurrent packet = eventChildGeneration event ->
      OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet)
    authenticateRight opposite rightMember matches leftParent leftComponent leftStamp =
      fromScan opposite rightMember matches leftParent leftComponent leftStamp
        (rightScannedBirths (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right
          (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)) opposite rightMember)
      where
        0 fromScan : (rightEvent : RegistrationEvent name key world error value) ->
          (rightIn : Elem rightEvent (rightScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right
            (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)))) ->
          (matched : RegistrationEventMatch (generatedGenerationBijection inputs) event rightEvent) ->
          generatedParent packet = eventParent event -> fiberComponent (generatedFiber packet) = eventComponent event ->
          generatedCurrent packet = eventChildGeneration event ->
          ScannedRegistrationBirth name key world error value Z right rightEvent ->
          OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet)
        fromScan rightEvent rightIn matched parent comp stamp scanned =
          case packetEventMetadata nameEq keyEq right alignedRight empty uniqueRight (generatedForward a9 packet) rightEvent scanned
            (scannedEventActorAtStamp nameEq right (generatedForward a9 packet) rightEvent scanned
              (trans (sym (generatedForwardGeneration a9 packet))
                (trans (cong (generationForward (generatedGenerationBijection inputs)) stamp) (matchedChildGeneration matched)))) of
            (rightParent, rightComponent, rightStamp) => MkOriginalReleaseBirthMatch event rightEvent leftMember rightIn matched
              (acceptedLeftEventParentBirth name key world error value nameEq left right (generatedGenerationBijection inputs)
                (generatedRegistrationTree inputs) event leftMember (leftMatchedActivation matched) (leftActivationPresent matched))
              (acceptedRightEventParentBirth name key world error value nameEq left right (generatedGenerationBijection inputs)
                (generatedRegistrationTree inputs) rightEvent rightIn (rightMatchedActivation matched) (rightActivationPresent matched))
              parent rightParent (trans comp (trans (matchedComponent matched) (sym rightComponent))) stamp rightStamp

||| Classify the actual original birth before transferring any owner identity.
||| A discard certifies a closing parent episode, not a paired parent.
export
0 matchOriginalReleaseOrClosing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  (left : Transitions first leftLast) -> (right : Transitions first rightLast) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right -> bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left -> UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  Either
    (classified : ClassifiedGeneratedBirth name key world error value Z left
      (leftScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right
        (generatedGenerationBijection inputs) (generatedRegistrationTree inputs))) (generatedActor packet) **
      DeletedClosingRegistration (coveredEvent classified) (afterActionOccurrence (scannedLocatedBirth (coveredBirth classified))))
    (OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet))
matchOriginalReleaseOrClosing {name} {key} {world} {error} {value}
  nameEq keyEq left right inputs a9 alignedLeft alignedRight empty uniqueLeft uniqueRight packet =
    case generatedControlBirth nameEq keyEq left alignedLeft empty uniqueLeft packet of
      (birth ** stamped) =>
        case acceptedLeftBirthCoverage name key world error value nameEq left right (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
          (generatedActor packet) (generatedParent packet) (fiberComponent (generatedFiber packet)) (generatedRegistrationActionOccurrence birth) of
          MkClassifiedGeneratedBirth event child scanned (Left retained) => Right
            (matchRetainedOriginalRelease nameEq keyEq left right inputs a9 alignedLeft alignedRight empty uniqueLeft uniqueRight packet event
              (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right (generatedGenerationBijection inputs)
                (generatedRegistrationTree inputs)) Refl retained (sym child))
          MkClassifiedGeneratedBirth event child scanned (Right discarded) => Left
            (MkClassifiedGeneratedBirth event child scanned (Right discarded) ** discarded)

||| Project the two actual right removals and strict physical order using
||| A9 on the ORIGINAL words only. Parent identity is proved separately.
export
0 originalA9OrderedRemoveHits :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  {left : Transitions first leftLast} -> {right : Transitions first rightLast} ->
  {renaming : RegistrationGenerationBijection name} ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right renaming) ->
  (early, late : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  generatedRemoval early = True -> generatedRemoval late = True ->
  LT (locatedActionOrdinal (generatedOccurrence early)) (locatedActionOrdinal (generatedOccurrence late)) ->
  (earlyHit : LocatedActionOccurrence (ORemove (generatedActor (generatedForward a9 early))) right **
    lateHit : LocatedActionOccurrence (ORemove (generatedActor (generatedForward a9 late))) right **
    (locatedActionOrdinal earlyHit = locatedActionOrdinal (generatedOccurrence (generatedForward a9 early)),
     locatedActionOrdinal lateHit = locatedActionOrdinal (generatedOccurrence (generatedForward a9 late)),
     LT (locatedActionOrdinal earlyHit) (locatedActionOrdinal lateHit)))
originalA9OrderedRemoveHits a9 early late earlyIsRemove lateIsRemove ordered =
  case packetRemoveOccurrence (generatedForward a9 early) (trans (generatedForwardKind a9 early) earlyIsRemove) of
    (earlyHit ** (earlyAt, earlyTag)) =>
      case packetRemoveOccurrence (generatedForward a9 late) (trans (generatedForwardKind a9 late) lateIsRemove) of
        (lateHit ** (lateAt, lateTag)) =>
          (earlyHit ** lateHit ** (earlyAt, lateAt,
            replace {p = \n => LT n (locatedActionOrdinal lateHit)} (sym earlyAt)
              (replace {p = LT (locatedActionOrdinal (generatedOccurrence (generatedForward a9 early)))} (sym lateAt)
                (generatedOrderPreserved a9 early late ordered))))

||| Only for a retained, independently matched birth of a supported parent
||| does the historical activation map agree here with the current name map.
||| No support or presence is presumed of the removed child itself.
export
0 matchedSupportedReleaseOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  (left : Transitions first leftLast) -> (right : Transitions first rightLast) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right -> bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  (a : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  (b : LocatedGeneratedOrchestration name key world error value nameEq right) ->
  OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs a b ->
  isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (generatedParent a) leftLast = True ->
  renameForward (currentNameBijection (endpointRenaming inputs)) (generatedParent a) = generatedParent b
matchedSupportedReleaseOwner {name} {key} {world} {error} {value} nameEq keyEq {leftLast} left right inputs leftAligned rightAligned empty unique a b retained supported =
  case acceptedSupportedParentForward name key world error value nameEq keyEq left right inputs leftAligned rightAligned empty unique
    (retainedLeftBirthEvent retained) (retainedRightBirthEvent retained) (retainedLeftBirthMember retained) (retainedRightBirthMember retained)
    (retainedReleaseMatch retained)
    (replace {p = \actor => isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} actor leftLast = True}
      (originalLeftReleaseParent retained) supported) of
    (_, _, parentRenamed) => trans (cong (renameForward (currentNameBijection (endpointRenaming inputs))) (originalLeftReleaseParent retained))
      (trans parentRenamed (sym (originalRightReleaseParent retained)))

0 noParentUnloadAfterHit :
  {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
  {first, lo, hi, last : SystemState name key value world error} ->
  (prior : Transitions first lo) -> (step : Transition lo hi) -> (later : Transitions hi last) ->
  NoParentUnload owner (appendTransitions prior (MoreTransitions step later)) -> NoParentUnload owner later
noParentUnloadAfterHit NoTransitions _ _ (NoParentUnloadStep _ _ _ safe) = safe
noParentUnloadAfterHit (MoreTransitions head tail) step later (NoParentUnloadStep _ _ _ safe) =
  noParentUnloadAfterHit tail step later safe

||| Restricted producer: the genuine original owner's no-recovery word rules
||| out discard. This is a sufficient research class, not a new paper premise.
export
0 matchOriginalReleaseWithNoRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  (left : Transitions first leftLast) -> (right : Transitions first rightLast) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right -> bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left -> UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq left) -> NoParentUnload (generatedParent packet) left ->
  OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet)
matchOriginalReleaseWithNoRecovery {name} {key} {world} {error} {value}
  nameEq keyEq left right inputs a9 alignedLeft alignedRight empty uniqueLeft uniqueRight packet noRecovery =
    case matchOriginalReleaseOrClosing nameEq keyEq left right inputs a9 alignedLeft alignedRight empty uniqueLeft uniqueRight packet of
      Right paired => paired
      Left (MkClassifiedGeneratedBirth event child scanned classification ** closing) =>
        case packetEventMetadata nameEq keyEq left alignedLeft empty uniqueLeft packet event scanned (sym child) of
          (parent, component, stamp) => void (noUnloadOccurs
            (noParentUnloadAfterHit (beforeActionOccurrence (scannedLocatedBirth scanned)) (locatedTransition (scannedLocatedBirth scanned))
              (afterActionOccurrence (scannedLocatedBirth scanned))
              (replace {p = NoParentUnload (eventParent event)} (sym (actionOccurrenceDecomposition (scannedLocatedBirth scanned)))
                (replace {p = \actor => NoParentUnload actor left} parent noRecovery))) (deletedParentEpisodeCloses closing))
  where
    0 noUnloadOccurs : {owner : name} -> {p, q : SystemState name key value world error} -> {suffix : Transitions p q} ->
      NoParentUnload owner suffix -> ActionOccurs (LUnload owner) suffix -> Void
    noUnloadOccurs NoParentUnloadEnd seen impossible
    noUnloadOccurs (NoParentUnloadStep _ _ distinct later) (ActionOccursHere _ _ exact) = distinct exact
    noUnloadOccurs (NoParentUnloadStep _ _ distinct later) (ActionOccursLater _ _ seen) = noUnloadOccurs later seen
