module DGamma.L2R31EpisodePhases

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31TerminalCatalog
import DGamma.L2R31EpisodeScan
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A actual catalog member and a native release hit jointly force its key
||| test. After this observation later roots need not have their own hit.
export
0 seedForcedByScannedHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  (slot : Nat) -> (0 hit : Elem slot (scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail)) ->
  keyForcedOrdinal ne ke trail (catalogOrdinal entry) = True
seedForcedByScannedHit {name} {key} {world} {error} {value} ne ke trail entry member slot hit =
  anyMappedMember id predicate (scanRootCatalog 0 trail) entry (elemMap id member)
    (rewrite self (catalogOrdinal entry) in positive
      (scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail) hit)
  where
    predicate : RootCatalogEntry name key world error value -> Bool
    predicate item = catalogOrdinal item == catalogOrdinal entry &&
      not (null (scanReleaseOrdinals ne ke (catalogComponent item) 0 (catalogOrdinal item) trail))
    0 self : (n : Nat) -> (n == n) = True
    self Z = Refl
    self (S n) = self n
    0 positive : (xs : List Nat) -> (0 present : Elem slot xs) -> not (null xs) = True
    positive [] present = absurd present
    positive (_ :: _) present = Refl

||| Include the actual Begin in the prefix before the extended owned core.
export
0 openedEpisodePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {comp : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor comp initial boundary) ->
  Transitions initial (afterBegin episode)
openedEpisodePrefix episode = appendTransitions (priorToBegin episode) (MoreTransitions (beginTransition (checkedBegin episode)) NoTransitions)

||| Physical core ends one edge after the genuine local release occurrence.
export
0 episodeEndsOnAttachedRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {comp : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor comp initial boundary) ->
  transitionCount (releaseCore episode) = S (locatedActionOrdinal (DGamma.L2R3Attached.AttachedRelease.releaseOccurrence (episodeLocalRelease episode)))
episodeEndsOnAttachedRelease episode =
  trans (releaseAppendCount (beforeRelease episode) (MoreTransitions (releaseEdge episode) NoTransitions))
    (trans (sym (plusSuccRightSucc (transitionCount (beforeRelease episode)) 0))
      (cong S (plusZeroRightNeutral (transitionCount (beforeRelease episode)))))

||| Raw split at the actual core boundaries, with the original suffix.
export
0 episodeCoreSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {comp : Component key value world error} ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor comp initial boundary) -> (tail : Transitions boundary final) ->
  appendTransitions (openedEpisodePrefix episode) (appendTransitions (releaseCore episode) tail) =
    appendTransitions (episodePrefixTrace episode) tail
episodeCoreSplit episode tail =
  trans (appendTransitionsAssociative (priorToBegin episode) (MoreTransitions (beginTransition (checkedBegin episode)) NoTransitions)
      (appendTransitions (releaseCore episode) tail))
    (sym (appendTransitionsAssociative (priorToBegin episode) (MoreTransitions (beginTransition (checkedBegin episode)) (releaseCore episode)) tail))

||| The absolute end of the genuine owned core equals the native stem cut.
export
0 openedEpisodeCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {comp : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor comp initial boundary) ->
  transitionCount (openedEpisodePrefix episode) + transitionCount (releaseCore episode) = transitionCount (episodePrefixTrace episode)
openedEpisodeCut episode = trans (sym (releaseAppendCount (openedEpisodePrefix episode) (releaseCore episode)))
  (cong transitionCount (appendTransitionsAssociative (priorToBegin episode)
    (MoreTransitions (beginTransition (checkedBegin episode)) NoTransitions) (releaseCore episode)))
