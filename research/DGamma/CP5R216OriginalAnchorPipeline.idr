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
