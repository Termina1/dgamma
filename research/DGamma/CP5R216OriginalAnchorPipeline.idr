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
