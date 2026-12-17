module DGamma.CP5R216OriginalToReachedRelease

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5R216OriginalRelease
import DGamma.CP5R216NativeReplayOrder
import DGamma.CP5R216ForwardRelease
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose original A9 with a genuine deletion-free right replay. The right
||| reached hits are produced from the native splice, not an asserted target
||| placement. This does not certify canonical capital or right-core owners.
export
0 originalA9ThroughRetainedRightReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, lo, ro, hi : SystemState name key value world error} ->
  {left : Transitions first lo} -> {right : Transitions first ro} -> {reached : Transitions first hi} ->
  {renaming : RegistrationGenerationBijection name} ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right renaming) ->
  (run : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq right reached) -> RemovalOrderReplay run ->
  (a, b : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  generatedRemoval a = True -> generatedRemoval b = True ->
  LT (locatedActionOrdinal (generatedOccurrence a)) (locatedActionOrdinal (generatedOccurrence b)) ->
  (early : LocatedActionOccurrence (ORemove (generatedActor (generatedForward a9 a))) reached **
   late : LocatedActionOccurrence (ORemove (generatedActor (generatedForward a9 b))) reached **
   (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) early) =
      locatedActionOrdinal (generatedOccurrence (generatedForward a9 a)),
    locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) late) =
      locatedActionOrdinal (generatedOccurrence (generatedForward a9 b)),
    LT (locatedActionOrdinal early) (locatedActionOrdinal late)))
originalA9ThroughRetainedRightReplay a9 run admitted a b removeA removeB leftOrder =
  case originalA9OrderedRemoveHits a9 a b removeA removeB leftOrder of
    (hitA ** hitB ** (atA, atB, ordered)) => case forwardOrderedRemovePair run admitted hitA hitB ordered of
      (early ** late ** (originA, originB, rightOrder)) =>
        (early ** late ** (trans originA atA, trans originB atB, rightOrder))
