module DGamma.CP5SelectedStructuralControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R48LastActiveOpening
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeCandidateGenerations
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5SelectedOpenCursor
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A present row's exact immutable fields come from its physical birth.
||| If the same birth were missing at the peer endpoint, it would have an
||| actual Remove there, and the same Remove would contradict freshness at
||| the still-current source name. No effect or accumulator law is used.
export
0 selectedResidentPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  NativeCandidateIDs ne ke left right -> UniqueRawNameInsertions name key world error value ne ke left ->
  bindings (registry initial) = [] ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry finalL) = Just cell ->
  (peer : Fiber name key value world error **
    (lookupFiber @{ne} actor (registry finalR) = Just peer,
     (fiberParent cell, fiberComponent cell) = (fiberParent peer, fiberComponent peer)))
selectedResidentPeer {name} {key} {world} {error} {value} {ne} {ke} {initial} {finalR} {left} {right}
    ids unique empty actor cell found =
  case scanGenerations ne Z [] left of
    MkGenerationScanResult lastL liveL scanL => case scanGenerations ne Z [] right of
      MkGenerationScanResult lastR liveR scanR => case currentDomainFromEmptyScan name key world error value ne ke
          left lastL liveL scanL alignedL empty actor cell found of
        (stamp ** currentL) => case candidateIDPeer ids (birthL cell found) of
          (born ** _ ** _) => case candidateCurrentOrRemoval ne ke right uniqueR scanR actor
              (fiberParent cell) (fiberComponent cell) born of
            Left removed => void (candidateCurrentExcludesRemoval ne ke left alignedL empty unique scanL actor stamp currentL
              (fst (candidateIDPeerBack ids removed)))
            Right currentR => case currentFiberFromEmptyScan name key world error value ne ke right lastR liveR scanR
                alignedR actor (locatedRegistrationGeneration born) currentR of
              (peer ** peerFound) => (peer ** (peerFound, uniqueRawBirthMetadata name key world error value ne ke right uniqueR
                actor (fiberParent cell) (fiberParent peer) (fiberComponent cell) (fiberComponent peer) born (birthR peer peerFound)))
  where
    0 alignedL : AlignedTransitions name key world error value ne ke left
    alignedL = wordAligned (physicalWordL ids)

    0 alignedR : AlignedTransitions name key world error value ne ke right
    alignedR = wordAligned (physicalWordR ids)

    0 uniqueR : UniqueRawNameInsertions name key world error value ne ke right
    uniqueR = candidateUniqueFromIDs ids unique

    0 birthL : (fiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry finalL) = Just fiber ->
      LocatedActionOccurrence (OInsert actor (fiberParent fiber) (fiberComponent fiber)) left
    birthL = rawMetadataBirthAtPrefix name key world error value ne ke left left NoTransitions
      (currentBirthTraceAppendEmpty name key world error value left) alignedL empty actor

    0 birthR : (fiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry finalR) = Just fiber ->
      LocatedActionOccurrence (OInsert actor (fiberParent fiber) (fiberComponent fiber)) right
    birthR = rawMetadataBirthAtPrefix name key world error value ne ke right right NoTransitions
      (currentBirthTraceAppendEmpty name key world error value right) alignedR empty actor

||| A current retirement bit is determined by the actual ORetire slot.
export
0 selectedRetirementAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  NativeCandidateIDs ne ke left right -> UniqueRawNameInsertions name key world error value ne ke left ->
  bindings (registry initial) = [] ->
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry finalL) = Just cellL ->
  lookupFiber @{ne} actor (registry finalR) = Just cellR -> retired cellL = retired cellR
selectedRetirementAgreement {name} {key} {world} {error} {value} {ne} {ke} {left} {right}
    ids unique empty actor cellL cellR foundL foundR = compare (retired cellL) (retired cellR) Refl Refl
  where
    0 compare : (a, b : Bool) -> retired cellL = a -> retired cellR = b -> retired cellL = retired cellR
    compare False False a b = trans a (sym b)
    compare True True a b = trans a (sym b)
    compare True False a b = void (nonretiredEndpointRejectsRetirement name key world error value ne ke right
      (wordAligned (physicalWordR ids)) empty (candidateUniqueFromIDs ids unique) actor cellR foundR b
      (fst (candidateIDPeer ids (retiredEndpointHasRetirement name key world error value ne ke left
        (wordAligned (physicalWordL ids)) empty actor cellL foundL a))))
    compare False True a b = void (nonretiredEndpointRejectsRetirement name key world error value ne ke left
      (wordAligned (physicalWordL ids)) empty unique actor cellL foundL a
      (fst (candidateIDPeerBack ids (retiredEndpointHasRetirement name key world error value ne ke right
        (wordAligned (physicalWordR ids)) empty actor cellR foundR b))))

||| Transfer actual Active membership via the last physical Begin, including
||| when the source's program is empty and its captured word has no letters.
export
0 selectedActivePeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (ids : NativeCandidateIDs ne ke left right) -> UniqueRawNameInsertions name key world error value ne ke left ->
  bindings (registry initial) = [] -> cursorWordSafe (physicalWordR ids) = True -> quiet @{ne} @{ke} finalR = True ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry finalL) = Just cell -> isActive (fiberLifecycle cell) = True ->
  (peer : Fiber name key value world error **
    (lookupFiber @{ne} actor (registry finalR) = Just peer,
     fiberComponent peer = fiberComponent cell, isActive (fiberLifecycle peer) = True))
selectedActivePeer {ne} {ke} {left} ids unique empty safe quietEnd actor cell found active =
  case l3r48LastActiveOpening ne ke actor left (wordAligned (physicalWordL ids)) empty cell found active of
    MkLastOpeningResult before afterState prior begin tail split _ =>
      attach (selectedBeginActive actor (physicalWordR ids) safe quietEnd
        (fst (candidateIDPeer ids (MkLocatedActionOccurrence before afterState prior (beginTransition begin) tail Refl split))))
  where
    0 attach : L3R65ActiveRow ne finalR actor ->
      (peer : Fiber name key value world error ** (lookupFiber @{ne} actor (registry finalR) = Just peer,
       fiberComponent peer = fiberComponent cell, isActive (fiberLifecycle peer) = True))
    attach (MkL3R65ActiveRow component parent bit table undo view seen) =
      case selectedResidentPeer ids unique empty actor cell found of
        (peer ** (peerFound, metadata)) => case justInjective (trans (sym peerFound) seen) of
          Refl => (_ ** (seen, sym (cong snd metadata), Refl))
