module DGamma.CP5R216OriginalAnchorPipeline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5R216NativeRelease
import DGamma.CP5R216OriginalRelease
import DGamma.CP5R216CanonicalReleaseOrder
import DGamma.CP5R216NativeReplayOrder
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Site selection is on the actual LEFT canonical capital. The shape and
||| prefix alignment are derived from that capital rather than guessed.
export
0 locateMarkedCanonicalRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (actor : name) -> (member : Elem actor (supportOrder (canonicalSchedule capital))) ->
  nativeBlockMarked (supportOrder (canonicalSchedule capital)) (decomposedBlock (canonicalActorBlockDecomposition capital)) actor = True ->
  BlockReleaseAnchor name key world error value nameEq keyEq actor (decomposedBlock (canonicalActorBlockDecomposition capital) actor member)
locateMarkedCanonicalRelease {name} nameEq keyEq protocol capital unique actor member marked =
  case releaseCapitalTargetFacts nameEq keyEq protocol capital unique of
    (aligned, _) => markedBlockRelease (canonicalTrace (canonicalSchedule capital)) aligned
      (replayInitialEmpty (chainReplayCapital (capitalPremises capital))) (supportOrder (canonicalSchedule capital))
      (asActors (orderUnique (supportLinearization (canonicalSchedule capital))))
      (decomposedBlock (canonicalActorBlockDecomposition capital)) actor member marked
  where
    0 asActors : {actors : List name} -> UniqueKeys actors -> UniqueActors actors
    asActors UniqueNil = EmptyActors
    asActors (UniqueCons fresh tail) = DistinctActor fresh (asActors tail)

||| For a sort with the proven source-local eligibility class, two genuinely
||| marked LEFT members produce two ordered right ORIGINAL A9 removals. The
||| left original parent is exact; right parent matching is a separate step.
export
0 markedCanonicalPairToRightOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, lo, ro : SystemState name key value world error} -> (left : Transitions first lo) -> {right : Transitions first ro} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  RemovalOrderReplay (sortingAdjacentDerivation (capitalSorted capital)) ->
  (a, b : name) -> (aIn : Elem a (supportOrder (canonicalSchedule capital))) -> (bIn : Elem b (supportOrder (canonicalSchedule capital))) ->
  BeforeIn a b (supportOrder (canonicalSchedule capital)) ->
  nativeBlockMarked (supportOrder (canonicalSchedule capital)) (decomposedBlock (canonicalActorBlockDecomposition capital)) a = True ->
  nativeBlockMarked (supportOrder (canonicalSchedule capital)) (decomposedBlock (canonicalActorBlockDecomposition capital)) b = True ->
  (early : LocatedGeneratedOrchestration name key world error value nameEq left **
   late : LocatedGeneratedOrchestration name key world error value nameEq left **
   (generatedParent early = a, generatedParent late = b,
    generatedRemoval early = True, generatedRemoval late = True,
    generatedRemoval (generatedForward a9 early) = True, generatedRemoval (generatedForward a9 late) = True,
    LT (locatedActionOrdinal (generatedOccurrence (generatedForward a9 early)))
       (locatedActionOrdinal (generatedOccurrence (generatedForward a9 late)))))
markedCanonicalPairToRightOriginal {name} {key} {world} {error} {value} nameEq keyEq protocol left inputs a9 capital unique admitted a b aIn bIn before markA markB =
  consume (locateMarkedCanonicalRelease nameEq keyEq protocol capital unique a aIn markA)
    (locateMarkedCanonicalRelease nameEq keyEq protocol capital unique b bIn markB)
  where
    0 consume :
      BlockReleaseAnchor name key world error value nameEq keyEq a (decomposedBlock (canonicalActorBlockDecomposition capital) a aIn) ->
      BlockReleaseAnchor name key world error value nameEq keyEq b (decomposedBlock (canonicalActorBlockDecomposition capital) b bIn) ->
      (early : LocatedGeneratedOrchestration name key world error value nameEq left **
       late : LocatedGeneratedOrchestration name key world error value nameEq left **
       (generatedParent early = a, generatedParent late = b,
        generatedRemoval early = True, generatedRemoval late = True,
        generatedRemoval (generatedForward a9 early) = True, generatedRemoval (generatedForward a9 late) = True,
        LT (locatedActionOrdinal (generatedOccurrence (generatedForward a9 early)))
           (locatedActionOrdinal (generatedOccurrence (generatedForward a9 late)))))
    consume firstAnchor secondAnchor =
      case canonicalReleasePairToRightOriginal nameEq keyEq protocol left inputs a9 capital unique admitted
        (anchorPacket firstAnchor) (anchorPacket secondAnchor) (anchorRemoval firstAnchor) (anchorRemoval secondAnchor)
        (anchoredReleasesFollowSupport (canonicalTrace (canonicalSchedule capital)) (canonicalActorBlockDecomposition capital)
          aIn bIn before firstAnchor secondAnchor) of
        (early ** late ** (rightKindA, rightKindB, ordered)) =>
          (originalReleasePacket early ** originalReleasePacket late **
            (trans (originalReleaseOwner early) (anchorOwner firstAnchor), trans (originalReleaseOwner late) (anchorOwner secondAnchor),
             originalReleaseKind early, originalReleaseKind late, rightKindA, rightKindB, ordered))

||| Only for the restricted original no-parent-recovery class, derive
||| retained child/parent pairing before identifying the A9 image's owner.
export
0 originalA9OwnerWithNoRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, lo, ro : SystemState name key value world error} -> (left : Transitions first lo) -> (right : Transitions first ro) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right -> bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left -> UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  NoParentUnload (generatedParent packet) left ->
  isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (generatedParent packet) lo = True ->
  (OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet),
   renameForward (currentNameBijection (endpointRenaming inputs)) (generatedParent packet) = generatedParent (generatedForward a9 packet))
originalA9OwnerWithNoRecovery {name} {key} {world} {error} {value} nameEq keyEq left right inputs a9 alignedLeft alignedRight empty uniqueLeft uniqueRight packet noRecovery supported =
  pairAndOwner (matchOriginalReleaseWithNoRecovery nameEq keyEq left right inputs a9 alignedLeft alignedRight empty uniqueLeft uniqueRight packet noRecovery)
  where
    0 pairAndOwner :
      OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet) ->
      (OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet),
       renameForward (currentNameBijection (endpointRenaming inputs)) (generatedParent packet) = generatedParent (generatedForward a9 packet))
    pairAndOwner paired = (paired, matchedSupportedReleaseOwner nameEq keyEq left right inputs alignedLeft alignedRight empty uniqueLeft
      packet (generatedForward a9 packet) paired supported)

||| Substantive original-anchored A9 transport. On this restricted producer
||| class, both selected, physically ordered LEFT anchors yield authentic
||| ordered RIGHT original removals with independently mapped parents.
||| No statement about right canonical retention, placement, or Eq62 follows.
export
0 markedCanonicalPairMatchedRightOwners :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, lo, ro : SystemState name key value world error} -> (left : Transitions first lo) -> (right : Transitions first ro) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left -> UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  RemovalOrderReplay (sortingAdjacentDerivation (capitalSorted capital)) ->
  (a, b : name) -> (aIn : Elem a (supportOrder (canonicalSchedule capital))) -> (bIn : Elem b (supportOrder (canonicalSchedule capital))) ->
  BeforeIn a b (supportOrder (canonicalSchedule capital)) ->
  nativeBlockMarked (supportOrder (canonicalSchedule capital)) (decomposedBlock (canonicalActorBlockDecomposition capital)) a = True ->
  nativeBlockMarked (supportOrder (canonicalSchedule capital)) (decomposedBlock (canonicalActorBlockDecomposition capital)) b = True ->
  NoParentUnload a left -> NoParentUnload b left ->
  (early : LocatedGeneratedOrchestration name key world error value nameEq left **
   late : LocatedGeneratedOrchestration name key world error value nameEq left **
   (OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs early (generatedForward a9 early),
    OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs late (generatedForward a9 late),
    generatedParent (generatedForward a9 early) = renameForward (currentNameBijection (endpointRenaming inputs)) a,
    generatedParent (generatedForward a9 late) = renameForward (currentNameBijection (endpointRenaming inputs)) b,
    generatedRemoval (generatedForward a9 early) = True, generatedRemoval (generatedForward a9 late) = True,
    LT (locatedActionOrdinal (generatedOccurrence (generatedForward a9 early)))
       (locatedActionOrdinal (generatedOccurrence (generatedForward a9 late)))))
markedCanonicalPairMatchedRightOwners {name} {key} {world} {error} {value} nameEq keyEq protocol {lo} left right inputs a9 capital uniqueLeft uniqueRight alignedRight admitted a b aIn bIn before markA markB safeA safeB =
  case markedCanonicalPairToRightOriginal nameEq keyEq protocol left inputs a9 capital uniqueLeft admitted a b aIn bIn before markA markB of
    (early ** late ** (ownerA, ownerB, _, _, kindA, kindB, positionOrder)) =>
      case matchOne a aIn early ownerA safeA of
        (matchedA, mappedA) => case matchOne b bIn late ownerB safeB of
          (matchedB, mappedB) => (early ** late ** (matchedA, matchedB, mappedA, mappedB, kindA, kindB, positionOrder))
  where
    0 matchOne : (selected : name) -> Elem selected (supportOrder (canonicalSchedule capital)) ->
      (packet : LocatedGeneratedOrchestration name key world error value nameEq left) ->
      generatedParent packet = selected -> NoParentUnload selected left ->
      (OriginalReleaseBirthMatch name key world error value nameEq keyEq inputs packet (generatedForward a9 packet),
       generatedParent (generatedForward a9 packet) = renameForward (currentNameBijection (endpointRenaming inputs)) selected)
    matchOne selected member packet same noRecovery =
      case originalA9OwnerWithNoRecovery nameEq keyEq left right inputs a9 (replayAligned (chainReplayCapital (capitalPremises capital)))
        alignedRight (replayInitialEmpty (chainReplayCapital (capitalPremises capital))) uniqueLeft uniqueRight packet
        (replace {p = \actor => NoParentUnload actor left} (sym same) noRecovery)
        (replace {p = \actor => isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} actor lo = True}
          (sym same) (orderSound (supportLinearization (canonicalSchedule capital)) selected member)) of
        (paired, parent) => (paired, trans (sym parent) (cong (renameForward (currentNameBijection (endpointRenaming inputs))) same))
