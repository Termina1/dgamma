module DGamma.CP5SelectedStructuralControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R45ClosedLife
import DGamma.CP5L3R45ClosedLifeAtLookup
import DGamma.CP5L3R47OrdinaryAccumulatorField
import DGamma.CP5L3R47ProviderSelectionEquality
import DGamma.CP5L3R47RenameView
import DGamma.CP5L3R47TargetViewAgreement
import DGamma.CP5L3R48LastActiveOpening
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeCandidateGenerations
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedProviders
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5SelectedOpenCursor
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Maybe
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

||| Committed provider lookup is invariant: two actual Active rows with
||| the same literal declaration provide the same keys, without comparing
||| their ordered row representations or the captured inverse.
export
0 selectedProviderAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (ids : NativeCandidateIDs ne ke left right) -> UniqueRawNameInsertions name key world error value ne ke left ->
  bindings (registry initial) = [] -> registryWellFormed @{ne} @{ke} initial = True ->
  cursorWordSafe (physicalWordL ids) = True -> cursorWordSafe (physicalWordR ids) = True ->
  quiet @{ne} @{ke} finalL = True -> quiet @{ne} @{ke} finalR = True ->
  TraceComponentsTotal ne ke left -> TraceComponentsTotal ne ke right ->
  (wanted : key) -> map (renameForward (identityNameBijection {name}))
    (providerOf {name} {key} {value} {world} {error} @{ne} @{ke} wanted (registry finalL)) =
    providerOf {name} {key} {value} {world} {error} @{ne} @{ke} wanted (registry finalR)
selectedProviderAgreement {ne} {ke} {initial} {finalL} {finalR} {left} {right}
    ids@(MkNativeCandidateIDs _ _ _ _ _ _ _ _ _) unique empty wf safeL safeR quietL quietR totalL totalR wanted =
  l3r47ProviderSelectionEquality identityNameBijection
    (providerOf @{ne} @{ke} wanted (registry finalL)) (providerOf @{ne} @{ke} wanted (registry finalR))
    (reachedProviderTransfer ne ke id finalL finalR
      (MkReachedFromEmpty initial right (wordAligned (physicalWordR ids)) empty wf) totalR
      (selectedActivePeer ids unique empty safeR quietR) wanted)
    (reachedProviderTransfer ne ke id finalR finalL
      (MkReachedFromEmpty initial left (wordAligned (physicalWordL ids)) empty wf) totalL
      (selectedActivePeer (reverseCandidateIDs ids) (candidateUniqueFromIDs ids unique) empty safeL quietL) wanted)

0 sameQuietLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  {lifeL, lifeR : Lifecycle key value world error name deps provision} ->
  {targetL, targetR : Maybe (View name deps)} ->
  L3R45ClosedLife lifeL targetL -> L3R45ClosedLife lifeR targetR -> targetL = targetR ->
  ((ul, ur : LocalState key value world provision -> LocalState key value world provision) ->
    (vl, vr : View name deps) -> lifeL = Active {error} ul vl -> lifeR = Active {error} ur vr -> AccumulatorRelated ul ur) ->
  LifecycleControlRelated lifeL lifeR
sameQuietLifecycle QuietClean QuietClean _ _ = InactiveControls Refl
sameQuietLifecycle QuietClean (QuietActive _ _) Refl _ impossible
sameQuietLifecycle (QuietActive _ _) QuietClean Refl _ impossible
sameQuietLifecycle {error} (QuietActive ul vl) (QuietActive ur vr) target undo =
  ActiveControls {error} (undo ul ur vl vr Refl Refl) (justInjective target)

0 sameNamespaceQuietRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (finalL, finalR : SystemState name key value world error) ->
  quiet @{ne} @{ke} finalL = True -> quiet @{ne} @{ke} finalR = True ->
  noFailedFibers finalL = True -> noFailedFibers finalR = True ->
  ((wanted : key) -> map (renameForward (identityNameBijection {name}))
    (providerOf {name} {key} {value} {world} {error} @{ne} @{ke} wanted (registry finalL)) =
    providerOf {name} {key} {value} {world} {error} @{ne} @{ke} wanted (registry finalR)) ->
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry finalL) = Just cellL -> lookupFiber @{ne} actor (registry finalR) = Just cellR ->
  fiberParent cellL = fiberParent cellR -> retired cellL = retired cellR ->
  (componentEq : fiberComponent cellL = fiberComponent cellR) -> L3R47OrdinaryAccumulatorField cellL cellR componentEq ->
  FiberControlRelated cellL cellR
sameNamespaceQuietRow {name} {key} {value} {world} {error} ne ke finalL finalR quietL quietR healthyL healthyR providers actor
    cellL@(MkFiber component pL bit tableL lifeL) cellR@(MkFiber _ pR _ tableR lifeR) foundL foundR parent Refl Refl undo =
  FibersControlRelated pL pR bit bit tableL tableR lifeL lifeR parent Refl
    (sameQuietLifecycle (l3r45ClosedLifeAtLookup ne ke finalL quietL healthyL actor cellL foundL)
      (l3r45ClosedLifeAtLookup ne ke finalR quietR healthyR actor cellR foundR)
      (trans (sym (renameTargetIdentity (targetFiber @{ne} @{ke} cellL (registry finalL))))
        (l3r47TargetViewAgreement ne ke identityNameBijection (registry finalL) (registry finalR) providers
          component pL pR bit tableL tableR lifeL lifeR)) undo)
  where
    0 renameViewIdentity : {deps : List key} -> (view : View name deps) -> l3r47RenameView identityNameBijection view = view
    renameViewIdentity EmptyView = Refl
    renameViewIdentity (ProviderView n rest) = cong (ProviderView n) (renameViewIdentity rest)

    0 renameTargetIdentity : {deps : List key} -> (target : Maybe (View name deps)) -> map (l3r47RenameView identityNameBijection) target = target
    renameTargetIdentity Nothing = Refl
    renameTargetIdentity (Just view) = cong Just (renameViewIdentity view)

||| Structural endpoint comparison for any two checked permutations of the
||| seed IDs. The only analytic input is the pointwise stored Active undo.
export
0 selectedControlsWith :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (ids : NativeCandidateIDs ne ke left right) -> UniqueRawNameInsertions name key world error value ne ke left ->
  bindings (registry initial) = [] -> registryWellFormed @{ne} @{ke} initial = True ->
  cursorWordSafe (physicalWordL ids) = True -> cursorWordSafe (physicalWordR ids) = True ->
  quiet @{ne} @{ke} finalL = True -> quiet @{ne} @{ke} finalR = True ->
  noFailedFibers finalL = True -> noFailedFibers finalR = True ->
  TraceComponentsTotal ne ke left -> TraceComponentsTotal ne ke right ->
  ((actor : name) -> (cellL, cellR : Fiber name key value world error) ->
    lookupFiber @{ne} actor (registry finalL) = Just cellL -> lookupFiber @{ne} actor (registry finalR) = Just cellR ->
    (componentEq : fiberComponent cellL = fiberComponent cellR) -> L3R47OrdinaryAccumulatorField cellL cellR componentEq) ->
  (actor : name) -> FiberControlMaybeRelated
    (lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry finalL))
    (lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry finalR))
selectedControlsWith {name} {key} {value} {world} {error} {ne} {ke} {finalL} {finalR}
    ids unique empty wf safeL safeR quietL quietR healthyL healthyR totalL totalR undo actor =
  seeLeft (lookupFiber @{ne} actor (registry finalL)) Refl
  where
    0 result : Type
    result = FiberControlMaybeRelated {name} {key} {value} {world} {error}
      (lookupFiber @{ne} actor (registry finalL)) (lookupFiber @{ne} actor (registry finalR))

    0 seeRight : lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry finalL) = Nothing ->
      (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry finalR) = seen -> result
    seeRight absent Nothing absentR = rewrite absent in rewrite absentR in NoControlFibers
    seeRight absent (Just cellR) foundR = case selectedResidentPeer (reverseCandidateIDs ids) (candidateUniqueFromIDs ids unique)
        empty actor cellR foundR of
      (_ ** (foundL, _)) => void (nothingIsNotJust (trans (sym absent) foundL))

    0 seeLeft : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry finalL) = seen -> result
    seeLeft Nothing absent = seeRight absent (lookupFiber @{ne} actor (registry finalR)) Refl
    seeLeft (Just cellL) foundL = case selectedResidentPeer ids unique empty actor cellL foundL of
      (cellR ** (foundR, meta)) => rewrite foundL in rewrite foundR in SomeControlFibers
        (sameNamespaceQuietRow ne ke finalL finalR quietL quietR healthyL healthyR
          (selectedProviderAgreement ids unique empty wf safeL safeR quietL quietR totalL totalR)
          actor cellL cellR foundL foundR (cong fst meta) (selectedRetirementAgreement ids unique empty actor cellL cellR foundL foundR)
          (cong snd meta) (undo actor cellL cellR foundL foundR (cong snd meta)))
