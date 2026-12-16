module DGamma.CP5NativeCandidateRootWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5NativeCandidateSiteControls
import DGamma.CP5NativeCandidateSiteMap
import DGamma.CP5R216OriginalRelease
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
0 rootControlLookup :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (s : SystemState name key value world error) -> (kind : Bool) -> (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry s) = Just cell ->
  rootCommand ne s (generatedOrchestrationAction name key world error value kind actor) = isRoot (Just (fiberParent cell))
rootControlLookup ne s False actor cell found = rewrite found in Refl
rootControlLookup ne s True actor cell found = rewrite found in Refl

private
0 literalRootControl :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, endL, endR : SystemState name key value world error} -> (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  AlignedTransitions name key world error value ne ke left -> AlignedTransitions name key world error value ne ke right ->
  bindings (registry initial) = [] -> UniqueRawNameInsertions name key world error value ne ke right -> LiteralSiteReplay left right ->
  (kind : Bool) -> (actor : name) ->
  (atL : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) left) ->
  (atR : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) right) ->
  rootCommand ne (actionBeforeState atL) (generatedOrchestrationAction name key world error value kind actor) =
  rootCommand ne (actionBeforeState atR) (generatedOrchestrationAction name key world error value kind actor)
literalRootControl {name} {key} {world} {error} {value} ne ke left right alignedL alignedR empty uniqueR sites kind actor atL atR =
  case controlSource ne ke left alignedL kind actor atL of
    (cellL ** foundL) => case controlSource ne ke right alignedR kind actor atR of
      (cellR ** foundR) => case locatedPeer sites (rawMetadataBirthAtPrefix name key world error value ne ke left
          (beforeActionOccurrence atL) (MoreTransitions (locatedTransition atL) (afterActionOccurrence atL))
          (actionOccurrenceDecomposition atL) (alignedBeforePhysicalHit atL alignedL) empty actor cellL foundL) of
        (birthR ** _) => trans (rootControlLookup ne (actionBeforeState atL) kind actor cellL foundL)
          (trans (cong (isRoot . Just . fst) (uniqueRawBirthMetadata name key world error value ne ke right uniqueR actor
            (fiberParent cellL) (fiberParent cellR) (fiberComponent cellL) (fiberComponent cellR) birthR
              (rawMetadataBirthAtPrefix name key world error value ne ke right
                (beforeActionOccurrence atR) (MoreTransitions (locatedTransition atR) (afterActionOccurrence atR))
                (actionOccurrenceDecomposition atR) (alignedBeforePhysicalHit atR alignedR) empty actor cellR foundR)))
            (sym (rootControlLookup ne (actionBeforeState atR) kind actor cellR foundR)))

||| Native classification of orchestration commands is invariant under
||| literal slot matching. A root-control label cannot secretly become a
||| generated control in the selected execution, or vice versa.
export
0 literalRootFlag :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, endL, endR : SystemState name key value world error} -> (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  AlignedTransitions name key world error value ne ke left -> AlignedTransitions name key world error value ne ke right ->
  bindings (registry initial) = [] -> UniqueRawNameInsertions name key world error value ne ke right -> LiteralSiteReplay left right ->
  (action : Action name key value world error) -> (atL : LocatedActionOccurrence action left) -> (atR : LocatedActionOccurrence action right) ->
  rootCommand ne (actionBeforeState atL) action = rootCommand ne (actionBeforeState atR) action
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (OInsert _ Root _) atL atR = Refl
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (OInsert _ (ChildOf _) _) atL atR = Refl
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (ORetire n) atL atR =
  literalRootControl ne ke left right alignedL alignedR empty uniqueR sites False n atL atR
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (ORemove n) atL atR =
  literalRootControl ne ke left right alignedL alignedR empty uniqueR sites True n atL atR
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (LBegin _) atL atR = Refl
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (LAdvance _) atL atR = Refl
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (LDivert _) atL atR = Refl
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (LLeave _) atL atR = Refl
literalRootFlag ne ke left right alignedL alignedR empty uniqueR sites (LUnload _) atL atR = Refl

public export
0 RootFlagsAtIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {initial, end : SystemState name key value world error} -> Transitions initial end -> List Nat -> (Nat -> Bool) -> Type
RootFlagsAtIDs ne tape ids test = {act : Action name key value world error} ->
  (location : LocatedActionOccurrence act tape) -> (id : Nat) -> idAtSite ids (locatedActionOrdinal location) = Just id ->
  rootCommand ne (actionBeforeState location) act = test id

private
0 prependRootLocation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end : SystemState name key value world error} -> (edge : Transition first cut) -> (tail : Transitions cut end) ->
  {action : Action name key value world error} -> (here : LocatedActionOccurrence action tail) ->
  (located : LocatedActionOccurrence action (MoreTransitions edge tail) **
    (actionBeforeState located = actionBeforeState here, locatedActionOrdinal located = S (locatedActionOrdinal here)))
prependRootLocation edge tail (MkLocatedActionOccurrence before afterState prior step rest exact split) =
  (MkLocatedActionOccurrence before afterState (MoreTransitions edge prior) step rest exact (cong (MoreTransitions edge) split) ** (Refl, Refl))

||| Read the actual root projection from the static class of each exact
||| occurrence ID. Filtering is performed at physical sites, not by labels
||| alone (which could not distinguish root and generated retirements).
export
0 rootProjectionFromIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) -> (test : Nat -> Bool) ->
  CanonicalWord ne ke (map label ids) tape -> RootFlagsAtIDs ne tape ids test -> rootProjection ne tape = map label (filter test ids)
rootProjectionFromIDs label [] test WordEnd flags = Refl
rootProjectionFromIDs {name} {key} {world} {error} {value} {ne} {ke} {initial} label (head :: ids) test
    (WordStep (label head) tag checked rest word) flags =
  select (test head) Refl (rootProjectionFromIDs label ids test word tailFlags)
  where
    0 tailFlags : RootFlagsAtIDs ne rest ids test
    tailFlags {act} location slot atTail = case prependRootLocation (Fired ne ke (label head) tag checked) rest location of
      (pre ** (cutExact, siteExact)) => trans (cong (\source => rootCommand ne source act) (sym cutExact))
        (flags pre slot (trans (cong (idAtSite (head :: ids)) siteExact) atTail))

    0 headFlag : rootCommand ne initial (label head) = test head
    headFlag = flags (MkLocatedActionOccurrence initial _ NoTransitions (Fired ne ke (label head) tag checked) rest Refl Refl) head Refl

    0 select : (root : Bool) -> test head = root -> rootProjection ne rest = map label (filter test ids) ->
      rootProjection ne (MoreTransitions (Fired {before = initial} ne ke (label head) tag checked) rest) = map label (filter test (head :: ids))
    select False seen exact = rewrite headFlag in rewrite seen in exact
    select True seen exact = rewrite headFlag in rewrite seen in cong (label head ::) exact

||| Transfer the authenticated root class of the actually decoded source
||| to the selected native execution. It does not need a separate native
||| class decoder or any class assumption for that selected execution.
export
0 rootFlagsThroughIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, endL, endR : SystemState name key value world error} -> (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (matched : NativeCandidateIDs ne ke left right) ->
  AlignedTransitions name key world error value ne ke left -> AlignedTransitions name key world error value ne ke right ->
  bindings (registry initial) = [] -> UniqueRawNameInsertions name key world error value ne ke left ->
  (isRootID : Nat -> Bool) -> RootFlagsAtIDs ne left (ownedIDsL matched) isRootID -> RootFlagsAtIDs ne right (ownedIDsR matched) isRootID
rootFlagsThroughIDs ne ke left right matched alignedL alignedR empty uniqueL isRootID sourceFlags {act} target id seen =
  case candidateIDPeerBack matched target of
    (source ** chosen ** (sameID, originID)) =>
      trans (sym (literalRootFlag ne ke left right alignedL alignedR empty (candidateUniqueFromIDs matched uniqueL)
        (literalSiteReplayFromIDs matched) act source target))
        (trans (sourceFlags source chosen originID) (cong isRootID (justInjective (trans (sym sameID) seen))))

||| The exact root-command word follows from the static root ID subsequence
||| equality and the source's physical decoding of those IDs.
export
0 candidateRootWordFromIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, endL, endR : SystemState name key value world error} -> (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (matched : NativeCandidateIDs ne ke left right) ->
  AlignedTransitions name key world error value ne ke left -> AlignedTransitions name key world error value ne ke right ->
  bindings (registry initial) = [] -> UniqueRawNameInsertions name key world error value ne ke left ->
  (isRootID : Nat -> Bool) -> RootFlagsAtIDs ne left (ownedIDsL matched) isRootID ->
  filter isRootID (ownedIDsL matched) = filter isRootID (ownedIDsR matched) -> rootProjection ne left = rootProjection ne right
candidateRootWordFromIDs ne ke left right matched alignedL alignedR empty uniqueL isRootID sourceFlags rooted =
  trans (rootProjectionFromIDs (sharedLabel matched) (ownedIDsL matched) isRootID (physicalWordL matched) sourceFlags)
    (trans (cong (map (sharedLabel matched)) rooted)
      (sym (rootProjectionFromIDs (sharedLabel matched) (ownedIDsR matched) isRootID (physicalWordR matched)
        (rootFlagsThroughIDs ne ke left right matched alignedL alignedR empty uniqueL isRootID sourceFlags))))

private
flagAt : List Bool -> Nat -> Maybe Bool
flagAt [] _ = Nothing
flagAt (h :: _) Z = Just h
flagAt (_ :: rest) (S site) = flagAt rest site

private
0 readRootFlagAtPhysicalCut :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  flagAt (rootFlags ne tape) (locatedActionOrdinal hit) = Just (rootCommand ne (actionBeforeState hit) action)
readRootFlagAtPhysicalCut {name} {key} {world} {error} {value} ne {tape} {action}
    (MkLocatedActionOccurrence before cut prior edge tail exact split) =
  trans (sym (cong (\run => flagAt (rootFlags ne run) (transitionCount prior)) split)) (read prior)
  where
    0 read : {start : SystemState name key value world error} -> (earlier : Transitions start before) ->
      flagAt (rootFlags ne (appendTransitions earlier (MoreTransitions edge tail))) (transitionCount earlier) = Just (rootCommand ne before action)
    read NoTransitions = cong (\label => Just (rootCommand ne before label)) exact
    read (MoreTransitions _ rest) = read rest

private
0 flagsReadID : (isRootID : Nat -> Bool) -> (ids : List Nat) -> (site : Nat) ->
  flagAt (map isRootID ids) site = map isRootID (idAtSite ids site)
flagsReadID isRootID [] site = Refl
flagsReadID isRootID (_ :: _) Z = Refl
flagsReadID isRootID (_ :: rest) (S site) = flagsReadID isRootID rest site

||| A classed physical source decoding can supply its root flags as a list
||| equation; this lemma identifies those very flags at dependent cuts.
export
0 rootFlagsFromPhysicalIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {initial, end : SystemState name key value world error} -> (tape : Transitions initial end) ->
  (ids : List Nat) -> (isRootID : Nat -> Bool) -> rootFlags ne tape = map isRootID ids -> RootFlagsAtIDs ne tape ids isRootID
rootFlagsFromPhysicalIDs ne tape ids isRootID exact {act} hit id seen = justInjective (trans (sym (readRootFlagAtPhysicalCut ne hit))
  (trans (cong (\flags => flagAt flags (locatedActionOrdinal hit)) exact)
    (trans (flagsReadID isRootID ids (locatedActionOrdinal hit)) (cong (map isRootID) seen))))
