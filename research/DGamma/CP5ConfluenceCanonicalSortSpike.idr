module DGamma.CP5ConfluenceCanonicalSortSpike

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP4TerminalRecovery
import DGamma.CP4DeletionRetainedAction
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4DeletionRelationalBoundary
import DGamma.CP4DeletionSelectedForeignControlCore
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorClassify
import DGamma.CP4Support
import DGamma.CP4SupportQuiescence
import DGamma.CP4SupportSolution
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceSortCuts
import DGamma.CP5ConfluenceSortPlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameOrdinalCapital
import DGamma.CP5ConfluenceWorkMeasureSpike
import DGamma.CP5ConfluenceRankObservationSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total

||| An open episode before sorting: its installed interval may contain arbitrary
||| foreign interleavings all the way to the final Active endpoint.
public export
record LocatedInterleavedOpenEpisode
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (selected : name)
  {initial, finalState : SystemState name key value world error}
  (global : Transitions initial finalState) where
  constructor MkLocatedInterleavedOpenEpisode
  openPreStart : SystemState name key value world error
  openStart : SystemState name key value world error
  openPrefix : Transitions initial openPreStart
  openBegin : BeginStep nameEq keyEq selected openPreStart openStart
  openInside : Transitions openStart finalState
  openInstalled : InstalledTrace name key world error value nameEq keyEq selected
    openInside
  openNoEarlierLifecycle : NoLifecycleBy selected openPrefix
  0 openActiveAtFinal : supportedActiveAt @{nameEq} selected finalState = True
  0 openDecomposition : appendTransitions openPrefix
    (MoreTransitions (beginTransition openBegin) openInside) = global

||| Structural consequence after every closing episode is deleted.  Uniqueness
||| is occurrence-indexed by the begin ordinal (`transitionCount openPrefix`),
||| avoiding the old prose-only claim of “exactly one”.
public export
record ClosingFreeTraceShape
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, finalState : SystemState name key value world error}
  (trace : Transitions initial finalState) where
  constructor MkClosingFreeTraceShape
  supportedOpenEpisode : (selected : name) ->
    isSupported @{nameEq} @{keyEq} selected finalState = True ->
    LocatedInterleavedOpenEpisode name key world error value nameEq keyEq
      selected trace
  0 supportedOpenEpisodeUnique : (selected : name) ->
    (supported : isSupported @{nameEq} @{keyEq} selected finalState = True) ->
    (other : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq
      selected trace) ->
    transitionCount (openPrefix (supportedOpenEpisode selected supported)) =
      transitionCount (openPrefix other)
  unsupportedTakesNoLifecycle : (selected : name) ->
    isSupported @{nameEq} @{keyEq} selected finalState = False ->
    NoLifecycleBy selected trace

||| Finite topological capital for the exact Equation-62 support relation.
public export
record SupportOrderingCapital
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (state : SystemState name key value world error) where
  constructor MkSupportOrderingCapital
  orderedSupportNames : List name
  orderedSupportLinearization : LinearizesSupport name key world error value
    nameEq keyEq state orderedSupportNames

||| Original-endpoint/reduced-endpoint bridge specialized to the one support
||| order chosen by canonicalization.  Endpoint withdrawal can erase a path
||| through an unsupported intermediate, so a reduced linearization does not in
||| general linearize the original endpoint.  The corrected bridge therefore
||| requires and retains the original-order witness instead of claiming a
||| universal transfer theorem.
public export
record CanonicalSupportTransport
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (originalFinal, reducedFinal : SystemState name key value world error)
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal)
  (order : List name) where
  constructor MkCanonicalSupportTransport
  0 supportTruthPreserved : (n : name) ->
    isSupported @{nameEq} @{keyEq} n originalFinal =
      isSupported @{nameEq} @{keyEq} n reducedFinal
  originalSupportLinearization :
    LinearizesSupport name key world error value nameEq keyEq originalFinal order
  inputPlacementToOriginal :
    {initial, inputFinal, canonicalFinal : SystemState name key value world error} ->
    {0 inputOriginal : Transitions initial inputFinal} ->
    (canonical : Transitions initial canonicalFinal) ->
    CanonicalInputPlacement name key world error value nameEq keyEq reducedFinal
      order inputOriginal canonical ->
    CanonicalInputPlacement name key world error value nameEq keyEq originalFinal
      order inputOriginal canonical

||| Sorting result with every recursive invariant, replay generator/stage
||| correspondence, external-input witness, and registration-accounting field
||| required by one-trace schedule assembly.
public export
record SortedClosingFreeTrace
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, originalFinal : SystemState name key value world error}
  (original : Transitions initial originalFinal)
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    originalFinal) where
  constructor MkSortedClosingFreeTrace
  sortedFinal : SystemState name key value world error
  sortedTrace : Transitions initial sortedFinal
  sortingReplayCorrespondence : RelationalReplayCorrespondence name key world
    error value original sortedTrace
  sortingAdjacentDerivation : FiniteAdjacentSwapDerivation name key world error
    value protocol nameEq keyEq original sortedTrace
  sortedPremises : ReplayInvariantBundle name key world error value protocol
    nameEq keyEq sortedTrace
  sortedSameInputs : SameExternalOrchestration nameEq original sortedTrace
  sortedBlock : (n : name) -> Elem n (orderedSupportNames ordering) ->
    LocatedOpenEpisodeBlock name key world error value nameEq keyEq n sortedTrace
  sortedBlocksFollowOrder : (earlier, later : name) ->
    (earlierIn : Elem earlier (orderedSupportNames ordering)) ->
    (laterIn : Elem later (orderedSupportNames ordering)) ->
    BeforeIn earlier later (orderedSupportNames ordering) ->
    BlockBefore name key world error value nameEq keyEq sortedTrace earlier later
      (sortedBlock earlier earlierIn) (sortedBlock later laterIn)
  0 sortedBlockRangesDisjoint : (earlier, later : name) ->
    (earlierIn : Elem earlier (orderedSupportNames ordering)) ->
    (laterIn : Elem later (orderedSupportNames ordering)) ->
    BeforeIn earlier later (orderedSupportNames ordering) ->
    (earlierPosition, laterPosition : Nat) ->
    LTE (S earlierPosition)
      (S (transitionCount (blockBody (sortedBlock earlier earlierIn)))) ->
    LTE (S laterPosition)
      (S (transitionCount (blockBody (sortedBlock later laterIn)))) ->
    Not (transitionCount (traceBeforeBlock (sortedBlock earlier earlierIn)) +
      earlierPosition =
      transitionCount (traceBeforeBlock (sortedBlock later laterIn)) +
      laterPosition)
  sortedLifecycleCoverage : LifecycleActorsCovered
    (orderedSupportNames ordering) sortedTrace
  sortedInputPlacement : CanonicalInputPlacement name key world error value
    nameEq keyEq originalFinal (orderedSupportNames ordering) original sortedTrace
  sortedEndpoint : CanonicalEndpointRelation name key world error value nameEq
    keyEq originalFinal sortedFinal
  0 sortedWithdrawsNoNames : endpointWithdrawnNames sortedEndpoint = []
  0 sortedWithdrawsNoGenerations :
    endpointWithdrawnGenerations sortedEndpoint = []
  sortedRegistrationTree : CanonicalRegistrationCorrespondence original
    sortedTrace (endpointWithdrawnGenerations sortedEndpoint)

||| Sorting occurrence provenance is computed from the explicit finite sequence
||| of O6-sealed adjacent-swap results.  There is no occurrence-map constructor
||| argument to clone independently of those operational nodes.
public export
0 sortingOccurrenceCorrespondence :
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq keyEq
    original ordering) ->
  ActionRegistrationReplayCorrespondence name key world error value original
    (sortedTrace sorted)
sortingOccurrenceCorrespondence sorted =
  finiteDerivationOccurrenceCorrespondence (sortingAdjacentDerivation sorted)

||| Research-side bridge from a fired transition to its action owner.  The
||| production analogue is private to CP3, so CanonicalSort owns the exact
||| projection it needs without widening the frozen production surface.
0 canonicalTransitionActorActionOwner :
  (transition : Transition before afterState) ->
  transitionActor transition = actionOwner (transitionAction transition)
canonicalTransitionActorActionOwner
  (Fired nameEq keyEq (OInsert actor parent component) tag checked) = Refl
canonicalTransitionActorActionOwner
  (Fired nameEq keyEq (ORetire actor) tag checked) = Refl
canonicalTransitionActorActionOwner
  (Fired nameEq keyEq (ORemove actor) tag checked) = Refl
canonicalTransitionActorActionOwner
  (Fired nameEq keyEq (LBegin actor) tag checked) = Refl
canonicalTransitionActorActionOwner
  (Fired nameEq keyEq (LAdvance actor) tag checked) = Refl
canonicalTransitionActorActionOwner
  (Fired nameEq keyEq (LDivert actor) tag checked) = Refl
canonicalTransitionActorActionOwner
  (Fired nameEq keyEq (LLeave actor) tag checked) = Refl
canonicalTransitionActorActionOwner
  (Fired nameEq keyEq (LUnload actor) tag checked) = Refl

||| CanonicalSort-local active-to-installed bridge.  CP3 proves the same fact
||| privately; repeating the total observation here avoids depending on that
||| private implementation or changing the frozen production API.
0 canonicalActiveImpliesInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  (state : SystemState name key value world error) ->
  activeAt @{nameEq} selected state = True ->
  installedAt @{nameEq} selected state = True
0 canonicalSupportedActiveImpliesInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  (state : SystemState name key value world error) ->
  supportedActiveAt @{nameEq} selected state = True ->
  installedAt @{nameEq} selected state = True
canonicalSupportedActiveImpliesInstalled nameEq selected state evidence
  with (lookupFiber @{nameEq} selected (registry state)) proof found
  canonicalSupportedActiveImpliesInstalled nameEq selected state evidence |
    Nothing = absurd evidence
  canonicalSupportedActiveImpliesInstalled nameEq selected state evidence |
    Just (MkFiber component parent retired table (Inactive outcome)) =
      absurd evidence
  canonicalSupportedActiveImpliesInstalled nameEq selected state evidence |
    Just (MkFiber component parent retired table
      (Reloading remaining accumulator view)) = absurd evidence
  canonicalSupportedActiveImpliesInstalled nameEq selected state evidence |
    Just (MkFiber component parent retired table (Active accumulator view)) = Refl
  canonicalSupportedActiveImpliesInstalled nameEq selected state evidence |
    Just (MkFiber component parent retired table
      (Unloading accumulator view outcome)) = absurd evidence

canonicalActiveImpliesInstalled nameEq selected state evidence
  with (lookupFiber @{nameEq} selected (registry state)) proof found
  canonicalActiveImpliesInstalled nameEq selected state evidence | Nothing =
    absurd evidence
  canonicalActiveImpliesInstalled nameEq selected state evidence | Just fiber
    with (fiberLifecycle fiber) proof lifecycle
    canonicalActiveImpliesInstalled nameEq selected state evidence | Just fiber |
      Inactive outcome = absurd evidence
    canonicalActiveImpliesInstalled nameEq selected state evidence | Just fiber |
      Reloading remaining accumulator view = absurd evidence
    canonicalActiveImpliesInstalled nameEq selected state evidence | Just fiber |
      Active accumulator view = Refl
    canonicalActiveImpliesInstalled nameEq selected state evidence | Just fiber |
      Unloading accumulator view outcome = absurd evidence

||| The endpoint of an installed trace remains installed.  This local fold is
||| kept alongside the CanonicalSort consumers because the equivalent anchor
||| classifier helper is private to its production module.
0 canonicalInstalledTraceEnd :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  InstalledTrace name key world error value nameEq keyEq selected trace ->
  installedAt @{nameEq} selected finalState = True
canonicalInstalledTraceEnd NoTransitions (InstalledEnd installed) = installed
canonicalInstalledTraceEnd
  (MoreTransitions (Fired nameEq keyEq action tag checked) rest)
  (InstalledStep action tag checked rest sourceInstalled tailInstalled) =
    canonicalInstalledTraceEnd rest tailInstalled

||| At a quiet endpoint, an installed fiber can only be Active.  The lookup and
||| lifecycle are eliminated once, at the observation that owns both facts.
0 canonicalQuietInstalledActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) ->
  quiet @{nameEq} @{keyEq} state = True ->
  (selected : name) -> installedAt @{nameEq} selected state = True ->
  supportedActiveAt @{nameEq} selected state = True
canonicalQuietInstalledActive nameEq keyEq state quietState selected installed
  with (lookupFiber @{nameEq} selected (registry state)) proof found
  canonicalQuietInstalledActive nameEq keyEq state quietState selected installed |
    Nothing = absurd installed
  canonicalQuietInstalledActive nameEq keyEq state quietState selected installed |
    Just (MkFiber component parent retired table (Inactive outcome)) =
      absurd installed
  canonicalQuietInstalledActive nameEq keyEq state quietState selected installed |
    Just (MkFiber component parent retired table
      (Reloading remaining accumulator view)) =
        absurd (quietFiberFromState nameEq keyEq state quietState selected
          (MkFiber component parent retired table
            (Reloading remaining accumulator view)) found)
  canonicalQuietInstalledActive nameEq keyEq state quietState selected installed |
    Just (MkFiber component parent retired table (Active accumulator view)) = Refl
  canonicalQuietInstalledActive nameEq keyEq state quietState selected installed |
    Just (MkFiber component parent retired table
      (Unloading accumulator view outcome)) =
        absurd (quietFiberFromState nameEq keyEq state quietState selected
          (MkFiber component parent retired table
            (Unloading accumulator view outcome)) found)

||| Extend an exact located closing episode when its containing trace is given a
||| checked right suffix.  The episode data are unchanged; only the trailing
||| decomposition is reassociated.
0 canonicalExtendLocatedClosingRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {initial, middle, finalState : SystemState name key value world error} ->
  (left : Transitions initial middle) ->
  (right : Transitions middle finalState) ->
  (global : Transitions initial finalState) ->
  appendTransitions left right = global ->
  LocatedClosedEpisode name key world error value nameEq keyEq selected left ->
  LocatedClosedEpisode name key world error value nameEq keyEq selected global
canonicalExtendLocatedClosingRight left right global decomposition
  (MkLocatedClosedEpisode preStart afterState beforeOpening episode afterClosing
    located) =
      MkLocatedClosedEpisode preStart afterState beforeOpening episode
        (appendTransitions afterClosing right)
        (rewrite sym (appendTransitionsAssociative
          (closedTransitions episode) afterClosing right) in
         rewrite sym (appendTransitionsAssociative beforeOpening
          (MoreTransitions (beginTransition (closedOpening episode))
            (appendTransitions (closedTransitions episode) afterClosing)) right) in
         rewrite located in decomposition)

0 canonicalFalseNotTrue : False = True -> Void
canonicalFalseNotTrue Refl impossible

||| A selected lifecycle occurrence in an initially empty segment whose endpoint
||| is uninstalled must close inside that segment.  The closing-free global
||| suffix extension then eliminates it.
0 canonicalLifecycleAbsentBeforeUninstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, middle, finalState, stepBefore, stepAfter :
    SystemState name key value world error} ->
  (left : Transitions initial middle) ->
  (right : Transitions middle finalState) ->
  (global : Transitions initial finalState) ->
  appendTransitions left right = global ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  bindings (registry initial) = [] ->
  installedAt @{nameEq} selected middle = False ->
  NoClosingEpisodes name key world error value nameEq keyEq global ->
  (action : Action name key value world error) ->
  (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action stepBefore =
    Just (tag, stepAfter)) ->
  actionOwner action = selected ->
  isLifecycleAction action = True ->
  OccursIn (Fired {before = stepBefore} {afterState = stepAfter}
    nameEq keyEq action tag checked) left ->
  Void
canonicalLifecycleAbsentBeforeUninstalled nameEq keyEq selected left right global
  decomposition aligned initialEmpty endpointUninstalled noClosing action tag
  checked owner lifecycle occurs =
    case classifyForeignLifecycleOccurrence nameEq keyEq selected action owner
      lifecycle tag checked left aligned occurs of
      (anchor ** ContinuationCloses closing) =>
        noClosing selected (canonicalExtendLocatedClosingRight left right global
          decomposition (closingOccurrenceGivesLocatedEpisode nameEq keyEq
            selected (Fired nameEq keyEq action tag checked) left aligned
            initialEmpty anchor closing))
      (anchor ** ContinuationStaysInstalled installed) =>
        canonicalFalseNotTrue (trans (sym endpointUninstalled)
          (canonicalInstalledTraceEnd (lifecycleAfterInstalled anchor) installed))

||| Fold an occurrence-level exclusion into the structural `NoLifecycleBy`
||| witness required by the closing-free shape.
0 canonicalNoLifecycleFromAbsence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (({stepBefore, stepAfter : SystemState name key value world error} ->
    (transition : Transition stepBefore stepAfter) ->
    OccursIn transition trace ->
    isLifecycleAction (transitionAction transition) = True ->
    transitionActor transition = selected -> Void)) ->
  NoLifecycleBy selected trace
canonicalNoLifecycleFromAbsence selected NoTransitions absent =
  NoLifecycleByEnd
canonicalNoLifecycleFromAbsence selected
  (MoreTransitions transition rest) absent =
    NoLifecycleByStep transition rest
      (\lifecycle, same => absent transition OccursHere lifecycle same)
      (canonicalNoLifecycleFromAbsence selected rest
        (\laterTransition, occurs, lifecycle, same =>
          absent laterTransition (OccursLater occurs) lifecycle same))

||| Any lifecycle occurrence of an endpoint-unsupported actor either supplies a
||| forbidden closed episode or survives installed to the quiet endpoint, where
||| support/active agreement contradicts endpoint unsupportedness.
0 canonicalUnsupportedLifecycleAbsent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState, stepBefore, stepAfter :
    SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  bindings (registry initial) = [] ->
  NoClosingEpisodes name key world error value nameEq keyEq trace ->
  quiet @{nameEq} @{keyEq} finalState = True ->
  SupportMatchesActive nameEq keyEq finalState ->
  isSupported @{nameEq} @{keyEq} selected finalState = False ->
  (action : Action name key value world error) ->
  (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action stepBefore =
    Just (tag, stepAfter)) ->
  OccursIn (Fired {before = stepBefore} {afterState = stepAfter}
    nameEq keyEq action tag checked) trace ->
  isLifecycleAction action = True ->
  transitionActor (Fired {before = stepBefore} {afterState = stepAfter}
    nameEq keyEq action tag checked) = selected ->
  Void
canonicalUnsupportedLifecycleAbsent nameEq keyEq selected trace aligned
  initialEmpty noClosing quietState supportMatches unsupported action tag checked
  occurs lifecycle actorSame =
    case classifyForeignLifecycleOccurrence nameEq keyEq selected action
      (trans (sym (canonicalTransitionActorActionOwner
        (Fired nameEq keyEq action tag checked))) actorSame)
      lifecycle tag checked trace aligned occurs of
      (anchor ** ContinuationCloses closing) =>
        noClosing selected (closingOccurrenceGivesLocatedEpisode nameEq keyEq
          selected (Fired nameEq keyEq action tag checked) trace aligned
          initialEmpty anchor closing)
      (anchor ** ContinuationStaysInstalled installed) =>
        canonicalFalseNotTrue (trans (sym unsupported)
          (trans (supportMatches selected)
            (canonicalQuietInstalledActive nameEq keyEq finalState quietState
              selected (canonicalInstalledTraceEnd
                (lifecycleAfterInstalled anchor) installed))))

||| Aligned traces expose the exact proof dictionaries needed by the lifecycle
||| classifiers while folding occurrence-level exclusion into `NoLifecycleBy`.
0 canonicalAlignedNoLifecycleFromAbsence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  (({stepBefore, stepAfter : SystemState name key value world error} ->
    (action : Action name key value world error) ->
    (tag : RuleTag) ->
    (checked : checkedApplyAction @{nameEq} @{keyEq} action stepBefore =
      Just (tag, stepAfter)) ->
    OccursIn (Fired {before = stepBefore} {afterState = stepAfter}
      nameEq keyEq action tag checked) trace ->
    isLifecycleAction action = True ->
    transitionActor (Fired {before = stepBefore} {afterState = stepAfter}
      nameEq keyEq action tag checked) = selected -> Void)) ->
  NoLifecycleBy selected trace
canonicalAlignedNoLifecycleFromAbsence nameEq keyEq selected NoTransitions
  AlignedEnd absent = NoLifecycleByEnd
canonicalAlignedNoLifecycleFromAbsence nameEq keyEq selected
  (MoreTransitions _ _) (AlignedStep action tag checked rest alignedRest) absent =
    NoLifecycleByStep (Fired nameEq keyEq action tag checked) rest
      (\lifecycle, same => absent action tag checked OccursHere lifecycle same)
      (canonicalAlignedNoLifecycleFromAbsence nameEq keyEq selected rest
        alignedRest
        (\laterAction, laterTag, laterChecked, occurs, lifecycle, same =>
          absent laterAction laterTag laterChecked (OccursLater occurs) lifecycle
            same))

||| Fully erased first-lifecycle view.  Every constructor binds the transition's
||| erased middle state and stored dictionaries through its exact indexed head;
||| no scan output is runtime-relevant.
public export
data ErasedFirstLifecycleView :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  Transitions initial finalState -> Type where
  ErasedLifecycleEnd :
    ErasedFirstLifecycleView name key world error value nameEq selected
      NoTransitions
  ErasedLifecycleHere :
    {first, middle, finalState : SystemState name key value world error} ->
    (0 transition : Transition first middle) ->
    (0 rest : Transitions middle finalState) ->
    (0 sameActor : transitionActor transition = selected) ->
    (0 lifecycle : isLifecycleAction (transitionAction transition) = True) ->
    ErasedFirstLifecycleView name key world error value nameEq selected
      (MoreTransitions transition rest)
  ErasedLifecycleSkipActor :
    {first, middle, finalState : SystemState name key value world error} ->
    (0 transition : Transition first middle) ->
    (0 rest : Transitions middle finalState) ->
    (0 distinctActor : Not (transitionActor transition = selected)) ->
    (0 later : ErasedFirstLifecycleView name key world error value nameEq selected
      rest) ->
    ErasedFirstLifecycleView name key world error value nameEq selected
      (MoreTransitions transition rest)
  ErasedLifecycleSkipAction :
    {first, middle, finalState : SystemState name key value world error} ->
    (0 transition : Transition first middle) ->
    (0 rest : Transitions middle finalState) ->
    (0 notLifecycle : isLifecycleAction (transitionAction transition) = False) ->
    (0 later : ErasedFirstLifecycleView name key world error value nameEq selected
      rest) ->
    ErasedFirstLifecycleView name key world error value nameEq selected
      (MoreTransitions transition rest)

0 erasedLifecycleViewOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {selected : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  ErasedFirstLifecycleView name key world error value nameEq selected trace ->
  Maybe Nat
erasedLifecycleViewOrdinal ErasedLifecycleEnd = Nothing
erasedLifecycleViewOrdinal
  (ErasedLifecycleHere transition rest sameActor lifecycle) = Just Z
erasedLifecycleViewOrdinal
  (ErasedLifecycleSkipActor transition rest distinctActor later) =
    map S (erasedLifecycleViewOrdinal later)
erasedLifecycleViewOrdinal
  (ErasedLifecycleSkipAction transition rest notLifecycle later) =
    map S (erasedLifecycleViewOrdinal later)

mutual
  0 erasedLifecycleActionDecision :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (selected : name) ->
    {first, middle, finalState : SystemState name key value world error} ->
    (transition : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    transitionActor transition = selected ->
    (observed : Bool) ->
    isLifecycleAction (transitionAction transition) = observed ->
    ErasedFirstLifecycleView name key world error value nameEq selected
      (MoreTransitions transition rest)
  erasedLifecycleActionDecision nameEq selected transition rest sameActor True
    lifecycle = ErasedLifecycleHere transition rest sameActor lifecycle
  erasedLifecycleActionDecision nameEq selected transition rest sameActor False
    notLifecycle = ErasedLifecycleSkipAction transition rest notLifecycle
      (erasedFirstLifecycleView nameEq selected rest)

  0 erasedLifecycleActorDecision :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (selected : name) ->
    {first, middle, finalState : SystemState name key value world error} ->
    (transition : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    Dec (transitionActor transition = selected) ->
    ErasedFirstLifecycleView name key world error value nameEq selected
      (MoreTransitions transition rest)
  erasedLifecycleActorDecision nameEq selected transition rest (Yes sameActor) =
    erasedLifecycleActionDecision nameEq selected transition rest sameActor
      (isLifecycleAction (transitionAction transition)) Refl
  erasedLifecycleActorDecision nameEq selected transition rest (No distinctActor) =
    ErasedLifecycleSkipActor transition rest distinctActor
      (erasedFirstLifecycleView nameEq selected rest)

  ||| Covering proof-level scan.  Quantity 0 is essential: the existential middle
  ||| of `MoreTransitions` is unavailable to runtime-relevant code.
  0 erasedFirstLifecycleView :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (selected : name) ->
    {initial, finalState : SystemState name key value world error} ->
    (trace : Transitions initial finalState) ->
    ErasedFirstLifecycleView name key world error value nameEq selected trace
  erasedFirstLifecycleView nameEq selected NoTransitions = ErasedLifecycleEnd
  erasedFirstLifecycleView nameEq selected
    (MoreTransitions transition rest) =
      erasedLifecycleActorDecision nameEq selected transition rest
        (decEq @{nameEq} (transitionActor transition) selected)

0 erasedLifecycleOrdinalAtHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (transition : Transition first middle) ->
  (rest : Transitions middle finalState) ->
  transitionActor transition = selected ->
  isLifecycleAction (transitionAction transition) = True ->
  (view : ErasedFirstLifecycleView name key world error value nameEq selected
    (MoreTransitions transition rest)) ->
  erasedLifecycleViewOrdinal view = Just Z
erasedLifecycleOrdinalAtHead nameEq selected transition rest sameActor lifecycle
  (ErasedLifecycleHere transition rest foundActor foundLifecycle) = Refl
erasedLifecycleOrdinalAtHead nameEq selected transition rest sameActor lifecycle
  (ErasedLifecycleSkipActor transition rest distinctActor later) =
    void (distinctActor sameActor)
erasedLifecycleOrdinalAtHead nameEq selected transition rest sameActor lifecycle
  (ErasedLifecycleSkipAction transition rest notLifecycle later) =
    void (canonicalFalseNotTrue (trans (sym notLifecycle) lifecycle))

0 erasedLifecycleOrdinalThroughExcludedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, middle, before, afterState, finalState :
    SystemState name key value world error} ->
  (transition : Transition first middle) ->
  (earlierRest : Transitions middle before) ->
  (opening : Transition before afterState) ->
  (later : Transitions afterState finalState) ->
  (isLifecycleAction (transitionAction transition) = True ->
    Not (transitionActor transition = selected)) ->
  ((tailView : ErasedFirstLifecycleView name key world error value nameEq selected
      (appendTransitions earlierRest (MoreTransitions opening later))) ->
    erasedLifecycleViewOrdinal tailView =
      Just (transitionCount earlierRest)) ->
  (view : ErasedFirstLifecycleView name key world error value nameEq selected
    (MoreTransitions transition
      (appendTransitions earlierRest (MoreTransitions opening later)))) ->
  erasedLifecycleViewOrdinal view = Just (S (transitionCount earlierRest))
erasedLifecycleOrdinalThroughExcludedHead nameEq selected transition earlierRest
  opening later excluded induction
  (ErasedLifecycleHere _ _ sameActor lifecycle) =
    void (excluded lifecycle sameActor)
erasedLifecycleOrdinalThroughExcludedHead nameEq selected transition earlierRest
  opening later excluded induction
  (ErasedLifecycleSkipActor _ _ distinctActor tailView) =
    cong (map S) (induction tailView)
erasedLifecycleOrdinalThroughExcludedHead nameEq selected transition earlierRest
  opening later excluded induction
  (ErasedLifecycleSkipAction _ _ notLifecycle tailView) =
    cong (map S) (induction tailView)

0 erasedLifecycleOrdinalAtOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {initial, before, afterState, finalState :
    SystemState name key value world error} ->
  {earlier : Transitions initial before} ->
  (noEarlier : NoLifecycleBy selected earlier) ->
  (opening : Transition before afterState) ->
  (later : Transitions afterState finalState) ->
  transitionActor opening = selected ->
  isLifecycleAction (transitionAction opening) = True ->
  (view : ErasedFirstLifecycleView name key world error value nameEq selected
    (appendTransitions earlier (MoreTransitions opening later))) ->
  erasedLifecycleViewOrdinal view = Just (transitionCount earlier)
erasedLifecycleOrdinalAtOpening nameEq selected NoLifecycleByEnd opening later
  sameActor lifecycle view =
    erasedLifecycleOrdinalAtHead nameEq selected opening later sameActor lifecycle
      view
erasedLifecycleOrdinalAtOpening nameEq selected
  (NoLifecycleByStep transition earlierRest excluded noEarlier) opening later
  sameActor lifecycle view =
    erasedLifecycleOrdinalThroughExcludedHead nameEq selected transition earlierRest
      opening later excluded
      (\tailView => erasedLifecycleOrdinalAtOpening nameEq selected noEarlier
        opening later sameActor lifecycle tailView)
      view

0 erasedLifecycleOrdinalAtDecomposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {initial, before, afterState, finalState :
    SystemState name key value world error} ->
  (earlier : Transitions initial before) ->
  (opening : Transition before afterState) ->
  (later : Transitions afterState finalState) ->
  (global : Transitions initial finalState) ->
  appendTransitions earlier (MoreTransitions opening later) = global ->
  NoLifecycleBy selected earlier ->
  transitionActor opening = selected ->
  isLifecycleAction (transitionAction opening) = True ->
  (view : ErasedFirstLifecycleView name key world error value nameEq selected
    global) ->
  erasedLifecycleViewOrdinal view = Just (transitionCount earlier)
erasedLifecycleOrdinalAtDecomposition nameEq selected earlier opening later
  (appendTransitions earlier (MoreTransitions opening later)) Refl noEarlier
  sameActor lifecycle view =
    erasedLifecycleOrdinalAtOpening nameEq selected noEarlier opening later
      sameActor lifecycle view

||| Every located open episode pins the erased scan to its opening ordinal.
0 erasedLifecycleOrdinalAtOpenEpisode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq
    keyEq selected global) ->
  erasedLifecycleViewOrdinal (erasedFirstLifecycleView nameEq selected global) =
    Just (transitionCount (openPrefix episode))
erasedLifecycleOrdinalAtOpenEpisode nameEq keyEq selected global
  (MkLocatedInterleavedOpenEpisode before afterState earlier opening later
    installed noEarlier active decomposition) =
      erasedLifecycleOrdinalAtDecomposition nameEq selected earlier
        (beginTransition opening) later global decomposition noEarlier Refl Refl
        (erasedFirstLifecycleView nameEq selected global)

||| A supported quiet endpoint has a last opening; closing-freedom makes it the
||| first selected lifecycle occurrence as well.
0 canonicalSupportedOpenEpisode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  NoClosingEpisodes name key world error value nameEq keyEq trace ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq
    keyEq trace) ->
  (selected : name) ->
  isSupported @{nameEq} @{keyEq} selected finalState = True ->
  LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected
    trace
canonicalSupportedOpenEpisode nameEq keyEq protocol trace noClosing premises
  selected supported =
    let activeFinal = trans
          (sym (replaySupportMatchesActive premises selected)) supported
        installedFinal = canonicalSupportedActiveImpliesInstalled nameEq selected
          _ activeFinal
        initialUninstalled = emptyRegistryUninstalled nameEq selected _
          (replayInitialEmpty premises)
    in case extractLastOpening nameEq keyEq selected trace
      (replayAligned premises) initialUninstalled installedFinal of
      MkLastOpeningResult before afterState earlier opening later decomposition
        installed =>
          let openingSourceUninstalled = fst (snd
                (lBeginBoundary nameEq keyEq selected before afterState LBeginTag
                  (beginEquation opening)))
              decomposedAligned = replace
                {p = \candidate => AlignedTransitions name key world error value
                  nameEq keyEq candidate}
                (sym decomposition) (replayAligned premises)
              earlierAligned = fst (alignedAppendSplit earlier
                (MoreTransitions (beginTransition opening) later)
                decomposedAligned)
              noEarlier = canonicalAlignedNoLifecycleFromAbsence nameEq keyEq
                selected earlier earlierAligned
                (\action, tag, checked, occurs, lifecycle, actorSame =>
                  canonicalLifecycleAbsentBeforeUninstalled nameEq keyEq selected
                    earlier (MoreTransitions (beginTransition opening) later)
                    trace decomposition earlierAligned
                    (replayInitialEmpty premises) openingSourceUninstalled
                    noClosing action tag checked
                    (trans (sym (canonicalTransitionActorActionOwner
                      (Fired nameEq keyEq action tag checked))) actorSame)
                    lifecycle occurs)
          in MkLocatedInterleavedOpenEpisode before afterState earlier opening
            later installed noEarlier activeFinal decomposition

||| Two open episodes for one actor share the proof-level first-lifecycle
||| ordinal, hence have equal occurrence ordinals.
0 canonicalOpenEpisodeOrdinalUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  (left, right : LocatedInterleavedOpenEpisode name key world error value
    nameEq keyEq selected global) ->
  transitionCount (openPrefix left) = transitionCount (openPrefix right)
canonicalOpenEpisodeOrdinalUnique nameEq keyEq selected global left right =
  justInjective (trans
    (sym (erasedLifecycleOrdinalAtOpenEpisode nameEq keyEq selected global left))
    (erasedLifecycleOrdinalAtOpenEpisode nameEq keyEq selected global right))

||| Derive the unique closing-free shape from the exact recursive bundle.
public export
0 closingFreeTraceShapeSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  NoClosingEpisodes name key world error value nameEq keyEq trace ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq trace ->
  ClosingFreeTraceShape name key world error value nameEq keyEq trace
closingFreeTraceShapeSpike nameEq keyEq protocol trace noClosing premises =
  MkClosingFreeTraceShape
    (\selected, supported => canonicalSupportedOpenEpisode nameEq keyEq protocol
      trace noClosing premises selected supported)
    (\selected, supported, other => canonicalOpenEpisodeOrdinalUnique nameEq
      keyEq selected trace
      (canonicalSupportedOpenEpisode nameEq keyEq protocol trace noClosing
        premises selected supported)
      other)
    (\selected, unsupported => canonicalAlignedNoLifecycleFromAbsence nameEq
      keyEq selected trace (replayAligned premises)
      (\action, tag, checked, occurs, lifecycle, actorSame =>
        canonicalUnsupportedLifecycleAbsent nameEq keyEq selected trace
          (replayAligned premises) (replayInitialEmpty premises) noClosing
          (replayQuiet premises) (replaySupportMatchesActive premises)
          unsupported action tag checked occurs lifecycle actorSame))

||| Transitivity for the non-strict protocol-rank order used by the stable-sort
||| invariant.  It is kept explicit so insertion preservation never depends on
||| an inferred `Transitive` implementation.
0 canonicalRankLTETransitive :
  {left, middle, right : Nat} ->
  LTE left middle ->
  LTE middle right ->
  LTE left right
canonicalRankLTETransitive LTEZero later = LTEZero
canonicalRankLTETransitive (LTESucc earlier) (LTESucc later) =
  LTESucc (canonicalRankLTETransitive earlier later)

||| The actual active lookup equation, without a separately mirrored evaluator.
0 canonicalSupportedActiveAtFound :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (state : SystemState name key value world error) ->
  (selected : name) -> (fiber : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry state) = Just fiber) ->
  (supportedActiveAt {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected state = isActive (fiberLifecycle fiber))
canonicalSupportedActiveAtFound name key world error value nameEq state selected fiber found =
  activePredicateAtFoundQ {name = name} {key = key} {value = value} {world = world} {error = error}
    nameEq state selected fiber found

||| Exact fiber, active observation and protocol rank owned by one erased lookup.
record CanonicalActiveRank
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name)
  (state : SystemState name key value world error) (selected : name) where
  constructor MkCanonicalActiveRank
  0 activeRankFiber : Fiber name key value world error
  0 activeRankFound : (lookupFiber {name = name} {key = key} {value = value}
    {world = world} {error = error} @{nameEq} selected (registry state) = Just activeRankFiber)
  0 activeRankActive : (isActive (fiberLifecycle activeRankFiber) = True)
  activeProtocolRank : Nat
  0 activeProtocolRankExact : (registrationRank protocol (fiberComponent activeRankFiber) = Just activeProtocolRank)

||| Missing lookup is observed at the actual exported predicate.
0 canonicalSupportedActiveAtMissing :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (state : SystemState name key value world error) -> (selected : name) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry state) = Nothing) ->
  (supportedActiveAt {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected state = False)
canonicalSupportedActiveAtMissing name key world error value nameEq state selected found =
  rewrite found in Refl

||| Rank extraction eliminates only the producer's returned rank witness.
0 canonicalActiveRankAtFound :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (state : SystemState name key value world error) -> (selected : name) ->
  (fiber : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry state) = Just fiber) ->
  (isActive (fiberLifecycle fiber) = True) ->
  RegistryProtocolRanked protocol nameEq state ->
  CanonicalActiveRank name key world error value protocol nameEq state selected
canonicalActiveRankAtFound name key world error value protocol nameEq state selected fiber found active ranked =
  case ranked selected fiber found of
    (rank ** hasRank) => MkCanonicalActiveRank fiber found active rank hasRank

||| One exact lookup split owns both absence exclusion and the rank payload.
0 canonicalSupportedRankObserved :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> (selected : name) ->
  (observed : Maybe (Fiber name key value world error)) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry state) = observed) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} @{keyEq} selected state = True) ->
  SupportMatchesActive nameEq keyEq state -> RegistryProtocolRanked protocol nameEq state ->
  CanonicalActiveRank name key world error value protocol nameEq state selected
canonicalSupportedRankObserved name key world error value protocol nameEq keyEq state selected Nothing found supported matches ranked =
  absurd (trans (sym (canonicalSupportedActiveAtMissing name key world error value nameEq state selected found))
    (trans (sym (matches selected)) supported))
canonicalSupportedRankObserved name key world error value protocol nameEq keyEq state selected (Just fiber) found supported matches ranked =
  canonicalActiveRankAtFound name key world error value protocol nameEq state selected fiber found
    (trans (sym (canonicalSupportedActiveAtFound name key world error value nameEq state selected fiber found))
      (trans (sym (matches selected)) supported)) ranked

||| The caller supplies support, never a chosen fiber or a chosen protocol rank.
0 canonicalSupportedRank :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> (selected : name) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} @{keyEq} selected state = True) ->
  SupportMatchesActive nameEq keyEq state -> RegistryProtocolRanked protocol nameEq state ->
  CanonicalActiveRank name key world error value protocol nameEq state selected
canonicalSupportedRank name key world error value protocol nameEq keyEq state selected supported matches ranked =
  canonicalSupportedRankObserved name key world error value protocol nameEq keyEq state selected
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry state)) Refl supported matches ranked

||| Executable total rank observation; absent/unranked names use zero only off the certified domain.
canonicalProtocolRank :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (state : SystemState name key value world error) -> name -> Nat
canonicalProtocolRank name key world error value protocol nameEq state selected =
  maybe 0 (\fiber => maybe 0 id (registrationRank protocol (fiberComponent fiber)))
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry state))

||| The defaulted executable observation agrees with each exact path rank witness.
0 canonicalProtocolRankExact :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (state : SystemState name key value world error) -> (selected : name) -> (rank : Nat) ->
  NameProtocolRank protocol nameEq state selected rank ->
  (canonicalProtocolRank name key world error value protocol nameEq state selected = rank)
canonicalProtocolRankExact name key world error value protocol nameEq state selected rank
  (MkNameProtocolRank fiber found ranked) = rewrite found in rewrite ranked in Refl

0 canonicalRankedSupportPathStrict :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (state : SystemState name key value world error) -> (lower, upper : name) ->
  RankedSupportPath protocol nameEq state lower upper ->
  LT (canonicalProtocolRank name key world error value protocol nameEq state lower)
    (canonicalProtocolRank name key world error value protocol nameEq state upper)
canonicalRankedSupportPathStrict name key world error value protocol nameEq state lower upper
  (MkRankedSupportPath lowerRank upperRank lowerWitness upperWitness increases) =
    rewrite canonicalProtocolRankExact name key world error value protocol nameEq state lower lowerRank lowerWitness in
    rewrite canonicalProtocolRankExact name key world error value protocol nameEq state upper upperRank upperWitness in increases

||| Every head is bounded by every following rank, with all order evidence erased.
data CanonicalRanksOrdered : (item : Type) -> (rank : item -> Nat) -> List item -> Type where
  CanonicalRanksNil : {item : Type} -> {rank : item -> Nat} -> CanonicalRanksOrdered item rank []
  CanonicalRanksCons : {item : Type} -> {rank : item -> Nat} ->
    (head : item) -> (rest : List item) ->
    (0 headBelow : (later : item) -> Elem later rest -> LTE (rank head) (rank later)) ->
    (0 tailOrdered : CanonicalRanksOrdered item rank rest) ->
    CanonicalRanksOrdered item rank (head :: rest)

||| Output and its full invariant are constructed together, never independently sorted.
record CanonicalRankSortResult (item : Type) (rank : item -> Nat) (source : List item) where
  constructor MkCanonicalRankSortResult
  rankSortedItems : List item
  0 rankSortedOrdered : CanonicalRanksOrdered item rank rankSortedItems
  0 rankSortedUnique : UniqueKeys rankSortedItems
  0 rankSortedForward : (selected : item) -> Elem selected source -> Elem selected rankSortedItems
  0 rankSortedBackward : (selected : item) -> Elem selected rankSortedItems -> Elem selected source

0 canonicalRanksTail : (item : Type) -> (rank : item -> Nat) ->
  (head : item) -> (rest : List item) ->
  CanonicalRanksOrdered item rank (head :: rest) -> CanonicalRanksOrdered item rank rest
canonicalRanksTail item rank head rest (CanonicalRanksCons head rest below ordered) = ordered

0 canonicalRanksHeadBelow : (item : Type) -> (rank : item -> Nat) ->
  (head : item) -> (rest : List item) -> CanonicalRanksOrdered item rank (head :: rest) ->
  (selected : item) -> Elem selected rest -> LTE (rank head) (rank selected)
canonicalRanksHeadBelow item rank head rest (CanonicalRanksCons head rest below ordered) = below

0 canonicalUniqueTail : (item : Type) -> (head : item) -> (rest : List item) ->
  UniqueKeys (head :: rest) -> UniqueKeys rest
canonicalUniqueTail item head rest (UniqueCons fresh unique) = unique

0 canonicalUniqueHeadAbsent : (item : Type) -> (head : item) -> (rest : List item) ->
  UniqueKeys (head :: rest) -> Not (Elem head rest)
canonicalUniqueHeadAbsent item head rest (UniqueCons fresh unique) = fresh

0 canonicalRanksLowerThroughHead : (item : Type) -> (rank : item -> Nat) ->
  (inserted, head : item) -> (rest : List item) -> LTE (rank inserted) (rank head) ->
  CanonicalRanksOrdered item rank (head :: rest) ->
  (selected : item) -> Elem selected (head :: rest) -> LTE (rank inserted) (rank selected)
canonicalRanksLowerThroughHead item rank inserted head rest before ordered selected present =
  case present of
    Here => before
    There later => canonicalRankLTETransitive before
      (canonicalRanksHeadBelow item rank head rest ordered selected later)

0 canonicalRankExistingForward : (item : Type) -> (inserted : item) -> (rest : List item) ->
  Elem inserted rest -> (selected : item) -> Elem selected (inserted :: rest) -> Elem selected rest
canonicalRankExistingForward item inserted rest existing selected present =
  case present of
    Here => existing
    There later => later

0 canonicalRankPushOldTail : (item : Type) -> (inserted, head : item) -> (rest : List item) ->
  (selected : item) -> Elem selected (head :: rest) -> Elem selected (head :: inserted :: rest)
canonicalRankPushOldTail item inserted head rest selected present =
  case present of
    Here => Here
    There later => There (There later)

0 canonicalRankSwapFront : (item : Type) -> (inserted, head : item) -> (rest : List item) ->
  (selected : item) -> Elem selected (inserted :: head :: rest) -> Elem selected (head :: inserted :: rest)
canonicalRankSwapFront item inserted head rest selected present =
  case present of
    Here => There Here
    There later => canonicalRankPushOldTail item inserted head rest selected later

0 canonicalRankConsMembership : (item : Type) -> (head : item) -> (left, right : List item) ->
  ((selected : item) -> Elem selected left -> Elem selected right) ->
  (selected : item) -> Elem selected (head :: left) -> Elem selected (head :: right)
canonicalRankConsMembership item head left right maps selected present =
  case present of
    Here => Here
    There later => There (maps selected later)

0 canonicalRankInsertedHeadAbsent : (item : Type) -> (inserted, head : item) -> (rest : List item) ->
  Not (Elem head rest) -> Not (Elem inserted (head :: rest)) -> Not (Elem head (inserted :: rest))
canonicalRankInsertedHeadAbsent item inserted head rest headFresh insertedFresh present =
  case present of
    Here => insertedFresh Here
    There later => headFresh later

0 canonicalRankHeadBelowInserted : (item : Type) -> (rank : item -> Nat) ->
  (inserted, head : item) -> (rest : List item) -> LTE (rank head) (rank inserted) ->
  ((selected : item) -> Elem selected rest -> LTE (rank head) (rank selected)) ->
  (selected : item) -> Elem selected (inserted :: rest) -> LTE (rank head) (rank selected)
canonicalRankHeadBelowInserted item rank inserted head rest before below selected present =
  case present of
    Here => before
    There later => below selected later

||| The comparison chooses a constructor that already owns the exact inserted list.
canonicalFreshRankInsertAt : (item : Type) -> (rank : item -> Nat) ->
  (inserted, head : item) -> (rest : List item) ->
  (0 ordered : CanonicalRanksOrdered item rank (head :: rest)) ->
  (0 unique : UniqueKeys (head :: rest)) ->
  (0 fresh : Not (Elem inserted (head :: rest))) ->
  Dec (LTE (rank inserted) (rank head)) -> CanonicalRankSortResult item rank (inserted :: rest) ->
  CanonicalRankSortResult item rank (inserted :: head :: rest)
canonicalFreshRankInsertAt item rank inserted head rest ordered unique fresh (Yes before) tailResult =
  MkCanonicalRankSortResult (inserted :: head :: rest)
    (CanonicalRanksCons inserted (head :: rest)
      (canonicalRanksLowerThroughHead item rank inserted head rest before ordered) ordered)
    (UniqueCons fresh unique) (\selected, present => present) (\selected, present => present)
canonicalFreshRankInsertAt item rank inserted head rest ordered unique fresh (No notBefore) tailResult =
  MkCanonicalRankSortResult (head :: rankSortedItems tailResult)
    (CanonicalRanksCons head (rankSortedItems tailResult)
      (\selected, present => canonicalRankHeadBelowInserted item rank inserted head rest
        (lteSuccLeft (notLTEImpliesGT notBefore))
        (canonicalRanksHeadBelow item rank head rest ordered) selected
        (rankSortedBackward tailResult selected present)) (rankSortedOrdered tailResult))
    (UniqueCons
      (\present => canonicalRankInsertedHeadAbsent item inserted head rest
        (canonicalUniqueHeadAbsent item head rest unique) fresh
        (rankSortedBackward tailResult head present)) (rankSortedUnique tailResult))
    (\selected, present => canonicalRankConsMembership item head (inserted :: rest)
      (rankSortedItems tailResult) (rankSortedForward tailResult) selected
      (canonicalRankSwapFront item inserted head rest selected present))
    (\selected, present => canonicalRankSwapFront item head inserted rest selected
      (canonicalRankConsMembership item head (rankSortedItems tailResult) (inserted :: rest)
        (rankSortedBackward tailResult) selected present))

||| Structural fresh insertion constructs membership, uniqueness and order in the same recursion.
canonicalFreshRankInsert : (item : Type) -> (rank : item -> Nat) ->
  (inserted : item) -> (rest : List item) ->
  (0 ordered : CanonicalRanksOrdered item rank rest) -> (0 unique : UniqueKeys rest) ->
  (0 fresh : Not (Elem inserted rest)) -> CanonicalRankSortResult item rank (inserted :: rest)
canonicalFreshRankInsert item rank inserted [] ordered unique fresh =
  MkCanonicalRankSortResult [inserted]
    (CanonicalRanksCons inserted [] (\selected, present => absurd present) CanonicalRanksNil)
    (UniqueCons fresh UniqueNil) (\selected, present => present) (\selected, present => present)
canonicalFreshRankInsert item rank inserted (head :: rest) ordered unique fresh =
  canonicalFreshRankInsertAt item rank inserted head rest ordered unique fresh
    (isLTE (rank inserted) (rank head))
    (canonicalFreshRankInsert item rank inserted rest
      (canonicalRanksTail item rank head rest ordered) (canonicalUniqueTail item head rest unique)
      (\present => fresh (There present)))

||| Duplicate elimination is part of the same package, not a later uniqueness claim.
canonicalRankInsertSeen : (item : Type) -> (rank : item -> Nat) ->
  (inserted : item) -> (rest : List item) ->
  (0 ordered : CanonicalRanksOrdered item rank rest) -> (0 unique : UniqueKeys rest) ->
  Dec (Elem inserted rest) -> CanonicalRankSortResult item rank (inserted :: rest)
canonicalRankInsertSeen item rank inserted rest ordered unique (Yes existing) =
  MkCanonicalRankSortResult rest ordered unique
    (canonicalRankExistingForward item inserted rest existing) (\selected, present => There present)
canonicalRankInsertSeen item rank inserted rest ordered unique (No fresh) =
  canonicalFreshRankInsert item rank inserted rest ordered unique fresh

canonicalRankInsert : (item : Type) -> (itemEq : DecEq item) -> (rank : item -> Nat) ->
  (inserted : item) -> (rest : List item) ->
  (0 ordered : CanonicalRanksOrdered item rank rest) -> (0 unique : UniqueKeys rest) ->
  CanonicalRankSortResult item rank (inserted :: rest)
canonicalRankInsert item itemEq rank inserted rest ordered unique =
  canonicalRankInsertSeen item rank inserted rest ordered unique (isElem @{itemEq} inserted rest)

||| Relate the newly inserted output to the original unsorted source, at construction.
canonicalRankSortCompose : (item : Type) -> (rank : item -> Nat) ->
  (head : item) -> (rest : List item) -> (tailResult : CanonicalRankSortResult item rank rest) ->
  CanonicalRankSortResult item rank (head :: rankSortedItems tailResult) ->
  CanonicalRankSortResult item rank (head :: rest)
canonicalRankSortCompose item rank head rest tailResult inserted =
  MkCanonicalRankSortResult (rankSortedItems inserted) (rankSortedOrdered inserted) (rankSortedUnique inserted)
    (\selected, present => rankSortedForward inserted selected
      (canonicalRankConsMembership item head rest (rankSortedItems tailResult)
        (rankSortedForward tailResult) selected present))
    (\selected, present => canonicalRankConsMembership item head (rankSortedItems tailResult) rest
      (rankSortedBackward tailResult) selected (rankSortedBackward inserted selected present))

canonicalRankSortStep : (item : Type) -> (itemEq : DecEq item) -> (rank : item -> Nat) ->
  (head : item) -> (rest : List item) -> CanonicalRankSortResult item rank rest ->
  CanonicalRankSortResult item rank (head :: rest)
canonicalRankSortStep item itemEq rank head rest tailResult =
  canonicalRankSortCompose item rank head rest tailResult
    (canonicalRankInsert item itemEq rank head (rankSortedItems tailResult)
      (rankSortedOrdered tailResult) (rankSortedUnique tailResult))

||| Total stable-rank insertion sort with simultaneous deduplication and full invariant.
||| Equal-ranked distinct names are inserted before the suffix; there is no compute-then-prove pass.
canonicalStableRankSort : (item : Type) -> (itemEq : DecEq item) -> (rank : item -> Nat) ->
  (source : List item) -> CanonicalRankSortResult item rank source
canonicalStableRankSort item itemEq rank [] =
  MkCanonicalRankSortResult [] CanonicalRanksNil UniqueNil
    (\selected, present => absurd present) (\selected, present => absurd present)
canonicalStableRankSort item itemEq rank (head :: rest) =
  canonicalRankSortStep item itemEq rank head rest (canonicalStableRankSort item itemEq rank rest)

0 canonicalRankBeforeFromHead : (item : Type) -> (rank : item -> Nat) ->
  (head : item) -> (rest : List item) -> (upper : item) ->
  LT (rank head) (rank upper) -> Elem upper (head :: rest) -> BeforeIn head upper (head :: rest)
canonicalRankBeforeFromHead item rank head rest upper strict upperIn =
  case upperIn of
    Here => void (succNotLTEpred strict)
    There later => BeforeHere later

0 canonicalRankBeforeUpperSplit : (item : Type) -> (rank : item -> Nat) ->
  (head : item) -> (rest : List item) -> (lower, upper : item) ->
  CanonicalRanksOrdered item rank (head :: rest) -> Elem lower rest ->
  LT (rank lower) (rank upper) ->
  (Elem upper rest -> BeforeIn lower upper rest) ->
  Elem upper (head :: rest) -> BeforeIn lower upper (head :: rest)
canonicalRankBeforeUpperSplit item rank head rest lower upper ordered lowerIn strict tailBefore upperIn =
  case upperIn of
    Here => void (LTImpliesNotGTE strict (canonicalRanksHeadBelow item rank head rest ordered lower lowerIn))
    There later => BeforeThere (tailBefore later)

0 canonicalRankBeforeLowerSplit : (item : Type) -> (rank : item -> Nat) ->
  (head : item) -> (rest : List item) -> (lower, upper : item) ->
  CanonicalRanksOrdered item rank (head :: rest) -> LT (rank lower) (rank upper) ->
  Elem upper (head :: rest) ->
  (Elem lower rest -> Elem upper rest -> BeforeIn lower upper rest) ->
  Elem lower (head :: rest) -> BeforeIn lower upper (head :: rest)
canonicalRankBeforeLowerSplit item rank head rest lower upper ordered strict upperIn tailBefore lowerIn =
  case lowerIn of
    Here => canonicalRankBeforeFromHead item rank head rest upper strict upperIn
    There later => canonicalRankBeforeUpperSplit item rank head rest lower upper ordered later strict
      (tailBefore later) upperIn

||| A strict protocol path rank becomes actual occurrence order in the sorted list.
0 canonicalRankOrderBefore : (item : Type) -> (rank : item -> Nat) -> (order : List item) ->
  CanonicalRanksOrdered item rank order -> (lower, upper : item) ->
  LT (rank lower) (rank upper) -> Elem lower order -> Elem upper order -> BeforeIn lower upper order
canonicalRankOrderBefore item rank [] ordered lower upper strict lowerIn upperIn = absurd lowerIn
canonicalRankOrderBefore item rank (head :: rest) ordered lower upper strict lowerIn upperIn =
  canonicalRankBeforeLowerSplit item rank head rest lower upper ordered strict upperIn
    (\lowerTail, upperTail => canonicalRankOrderBefore item rank rest
      (canonicalRanksTail item rank head rest ordered) lower upper strict lowerTail upperTail) lowerIn

0 canonicalListMemberKnownYes : (item : Type) -> (itemEq : DecEq item) ->
  (selected, head : item) -> (rest : List item) -> (same : selected = head) ->
  (decEq @{itemEq} selected head = Yes same) -> listMember @{itemEq} selected (head :: rest) = True
canonicalListMemberKnownYes item itemEq selected selected rest Refl observed = rewrite observed in Refl

0 canonicalListMemberKnownNo : (item : Type) -> (itemEq : DecEq item) ->
  (selected, head : item) -> (rest : List item) -> (different : Not (selected = head)) ->
  (decEq @{itemEq} selected head = No different) ->
  listMember @{itemEq} selected (head :: rest) = listMember @{itemEq} selected rest
canonicalListMemberKnownNo item itemEq selected head rest different observed = rewrite observed in Refl

0 canonicalListMemberCompleteStep : (item : Type) -> (itemEq : DecEq item) ->
  (selected, head : item) -> (rest : List item) ->
  (listMember @{itemEq} selected rest = True -> Elem selected rest) ->
  (decision : Dec (selected = head)) -> (decEq @{itemEq} selected head = decision) ->
  listMember @{itemEq} selected (head :: rest) = True -> Elem selected (head :: rest)
canonicalListMemberCompleteStep item itemEq selected head rest complete (Yes same) observed present =
  rewrite same in Here
canonicalListMemberCompleteStep item itemEq selected head rest complete (No different) observed present =
  There (complete (trans (sym (canonicalListMemberKnownNo item itemEq selected head rest different observed)) present))

0 canonicalListMemberComplete : (item : Type) -> (itemEq : DecEq item) ->
  (selected : item) -> (values : List item) -> listMember @{itemEq} selected values = True -> Elem selected values
canonicalListMemberComplete item itemEq selected [] present = absurd present
canonicalListMemberComplete item itemEq selected (head :: rest) present =
  canonicalListMemberCompleteStep item itemEq selected head rest
    (canonicalListMemberComplete item itemEq selected rest) (decEq @{itemEq} selected head) Refl present

0 canonicalListMemberSoundNo : (item : Type) -> (itemEq : DecEq item) ->
  (selected, head : item) -> (rest : List item) -> Not (selected = head) ->
  (listMember @{itemEq} selected (head :: rest) = listMember @{itemEq} selected rest) ->
  (Elem selected rest -> listMember @{itemEq} selected rest = True) ->
  Elem selected (head :: rest) -> listMember @{itemEq} selected (head :: rest) = True
canonicalListMemberSoundNo item itemEq selected head rest different observed sound present =
  case present of
    Here => void (different Refl)
    There later => trans observed (sound later)

0 canonicalListMemberSoundStep : (item : Type) -> (itemEq : DecEq item) ->
  (selected, head : item) -> (rest : List item) ->
  (Elem selected rest -> listMember @{itemEq} selected rest = True) ->
  (decision : Dec (selected = head)) -> (decEq @{itemEq} selected head = decision) ->
  Elem selected (head :: rest) -> listMember @{itemEq} selected (head :: rest) = True
canonicalListMemberSoundStep item itemEq selected head rest sound (Yes same) observed present =
  canonicalListMemberKnownYes item itemEq selected head rest same observed
canonicalListMemberSoundStep item itemEq selected head rest sound (No different) observed present =
  canonicalListMemberSoundNo item itemEq selected head rest different
    (canonicalListMemberKnownNo item itemEq selected head rest different observed) sound present

0 canonicalListMemberSound : (item : Type) -> (itemEq : DecEq item) ->
  (selected : item) -> (values : List item) -> Elem selected values -> listMember @{itemEq} selected values = True
canonicalListMemberSound item itemEq selected [] present = absurd present
canonicalListMemberSound item itemEq selected (head :: rest) present =
  canonicalListMemberSoundStep item itemEq selected head rest
    (canonicalListMemberSound item itemEq selected rest) (decEq @{itemEq} selected head) Refl present

||| Assemble exactly LinearizesSupport from the producer-owned sorted support set.
0 canonicalSupportOrderingFromSort :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) ->
  RegistryProtocolRanked protocol nameEq state -> RegistryParentRanksIncrease protocol nameEq state ->
  CanonicalRankSortResult name (canonicalProtocolRank name key world error value protocol nameEq state)
    (supportSet {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} @{keyEq} state) ->
  SupportOrderingCapital name key world error value nameEq keyEq state
canonicalSupportOrderingFromSort name key world error value protocol nameEq keyEq state ranked parentRanked sorted =
  MkSupportOrderingCapital (rankSortedItems sorted)
    (MkLinearizesSupport (rankSortedUnique sorted)
      (\selected, present => canonicalListMemberSound name nameEq selected
        (supportSet {name = name} {key = key} {value = value} {world = world} {error = error}
          @{nameEq} @{keyEq} state) (rankSortedBackward sorted selected present))
      (\selected, supported => rankSortedForward sorted selected
        (canonicalListMemberComplete name nameEq selected
          (supportSet {name = name} {key = key} {value = value} {world = world} {error = error}
            @{nameEq} @{keyEq} state) supported))
      (\lower, upper, path, lowerIn, upperIn => canonicalRankOrderBefore name
        (canonicalProtocolRank name key world error value protocol nameEq state)
        (rankSortedItems sorted) (rankSortedOrdered sorted) lower upper
        (canonicalRankedSupportPathStrict name key world error value protocol nameEq state lower upper
          (supportPathRankIncreases {name = name} {key = key} {value = value} {world = world} {error = error}
            protocol nameEq state ranked parentRanked path)) lowerIn upperIn))

||| Concrete reduction checks: nonmonotone ranks with a duplicate, and stable equal-rank names.
0 canonicalRankSortConcreteChecks :
  (rankSortedItems (canonicalStableRankSort Nat %search (\selected => selected) [3, 1, 2, 1, 0]) = [0, 1, 2, 3],
   rankSortedItems (canonicalStableRankSort Nat %search (\selected => 0) [3, 1, 2]) = [3, 1, 2])
canonicalRankSortConcreteChecks = (Refl, Refl)

||| Construct the finite linearization from re-established Lemma-68 capital.
public export
0 supportOrderingSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq trace ->
  SupportOrderingCapital name key world error value nameEq keyEq finalState
supportOrderingSpike {name} {key} {world} {error} {value} {finalState} nameEq keyEq protocol trace bundle =
  canonicalSupportOrderingFromSort name key world error value protocol nameEq keyEq finalState
    (replayProtocolRanked bundle) (replayParentRanksIncrease bundle)
    (canonicalStableRankSort name nameEq
      (canonicalProtocolRank name key world error value protocol nameEq finalState)
      (supportSet {name = name} {key = key} {value = value} {world = world} {error = error}
        @{nameEq} @{keyEq} finalState))

||| Empty withdrawal lists have no inhabitants.  Keeping this eliminator local
||| avoids depending on the private analogue in the production support module.
0 canonicalElemEmpty : Elem item [] -> Void
canonicalElemEmpty Here impossible
canonicalElemEmpty (There later) impossible

||| Sorting base case: an unchanged endpoint is a canonical endpoint relation
||| with no current-name or historical-generation withdrawals.
0 canonicalSortingIdentityEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) ->
  CanonicalEndpointRelation name key world error value nameEq keyEq state state
canonicalSortingIdentityEndpoint nameEq keyEq state =
  MkCanonicalEndpointRelation [] []
    (MkEffectStateRelated Refl (\selected => Refl))
    (\selected, outside => fiberControlMaybeReflexive
      (lookupFiber @{nameEq} selected (registry state)))
    (\selected, present => void (canonicalElemEmpty present))
    (\selected, present => void (canonicalElemEmpty present))

||| Base assembly for a trace that already has the required actor blocks and
||| input placement.  This is the terminal case of the stable sorting proof.
0 canonicalSortedIdentity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq
    keyEq trace) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    finalState) ->
  (blocks : (n : name) -> Elem n (orderedSupportNames ordering) ->
    LocatedOpenEpisodeBlock name key world error value nameEq keyEq n trace) ->
  (blocksFollowOrder : (earlier, later : name) ->
    (earlierIn : Elem earlier (orderedSupportNames ordering)) ->
    (laterIn : Elem later (orderedSupportNames ordering)) ->
    BeforeIn earlier later (orderedSupportNames ordering) ->
    BlockBefore name key world error value nameEq keyEq trace earlier later
      (blocks earlier earlierIn) (blocks later laterIn)) ->
  ((earlier, later : name) ->
    (earlierIn : Elem earlier (orderedSupportNames ordering)) ->
    (laterIn : Elem later (orderedSupportNames ordering)) ->
    BeforeIn earlier later (orderedSupportNames ordering) ->
    (earlierPosition, laterPosition : Nat) ->
    LTE (S earlierPosition) (S (transitionCount
      (blockBody (blocks earlier earlierIn)))) ->
    LTE (S laterPosition) (S (transitionCount
      (blockBody (blocks later laterIn)))) ->
    Not (transitionCount (traceBeforeBlock (blocks earlier earlierIn)) +
      earlierPosition = transitionCount
        (traceBeforeBlock (blocks later laterIn)) + laterPosition)) ->
  LifecycleActorsCovered (orderedSupportNames ordering) trace ->
  CanonicalInputPlacement name key world error value nameEq keyEq finalState
    (orderedSupportNames ordering) trace trace ->
  CanonicalRegistrationCorrespondence trace trace [] ->
  SortedClosingFreeTrace name key world error value protocol nameEq keyEq trace
    ordering
canonicalSortedIdentity nameEq keyEq protocol trace premises ordering blocks
  blocksFollowOrder rangesDisjoint lifecycleCoverage inputPlacement
  registrationTree =
    MkSortedClosingFreeTrace finalState trace
      (finiteDerivationReplayCorrespondence
        (the (FiniteAdjacentSwapDerivation name key world error value protocol
          nameEq keyEq trace trace) FiniteAdjacentSwapDone))
      (the (FiniteAdjacentSwapDerivation name key world error value protocol
        nameEq keyEq trace trace) FiniteAdjacentSwapDone) premises
      (sameExternalOrchestrationReflexiveSpike nameEq trace)
      blocks blocksFollowOrder rangesDisjoint lifecycleCoverage inputPlacement
      (canonicalSortingIdentityEndpoint nameEq keyEq finalState) Refl Refl
      registrationTree

||| O17 reached-state core: each transport fact is indexed by the same current trace.
||| Block ranges and a fixed desired order are later refinements, not assumed here.
record CanonicalSortingReplayState
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, originalFinal : SystemState name key value world error}
  (original : Transitions initial originalFinal) where
  constructor MkCanonicalSortingReplayState
  sortingCurrentFinal : SystemState name key value world error
  sortingCurrentTrace : Transitions initial sortingCurrentFinal
  0 sortingReplayDerivation : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    original sortingCurrentTrace
  0 sortingCurrentPremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq sortingCurrentTrace
  0 sortingCurrentExternal : SameExternalOrchestration nameEq original sortingCurrentTrace
  0 sortingCurrentEndpoint : RelationalReplayEndpoint name key world error value nameEq keyEq
    originalFinal sortingCurrentFinal

||| The current order is freshly produced from that exact reached bundle, not a fixed-order transport theorem.
0 canonicalSortingCurrentOrdering :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  SupportOrderingCapital name key world error value nameEq keyEq (sortingCurrentFinal current)
canonicalSortingCurrentOrdering name key world error value protocol nameEq keyEq current =
  supportOrderingSpike nameEq keyEq protocol (sortingCurrentTrace current) (sortingCurrentPremises current)

||| Generator/stage provenance is computed from the operational nodes, never copied independently.
0 canonicalSortingReplayCorrespondence :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  RelationalReplayCorrespondence name key world error value original (sortingCurrentTrace current)
canonicalSortingReplayCorrespondence name key world error value protocol nameEq keyEq current =
  finiteDerivationReplayCorrespondence (sortingReplayDerivation current)

||| Action/generation origin is the exact finite derivation fold.
0 canonicalSortingOccurrenceCorrespondence :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  ActionRegistrationReplayCorrespondence name key world error value original (sortingCurrentTrace current)
canonicalSortingOccurrenceCorrespondence name key world error value protocol nameEq keyEq current =
  finiteDerivationOccurrenceCorrespondence (sortingReplayDerivation current)

0 canonicalSortingReplayStart :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (initial, originalFinal : SystemState name key value world error) ->
  (original : Transitions initial originalFinal) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  CanonicalSortingReplayState name key world error value protocol nameEq keyEq original
canonicalSortingReplayStart name key world error value protocol nameEq keyEq initial originalFinal original premises =
  MkCanonicalSortingReplayState originalFinal original FiniteAdjacentSwapDone premises
    (sameExternalOrchestrationReflexiveSpike nameEq original)
    (relationalReplayEndpointReflexiveSpike nameEq keyEq originalFinal (replayFinalWellFormed premises))

0 canonicalSortingDerivationAppend :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceFinal, middleFinal, targetFinal : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (middleTrace : Transitions initial middleFinal) ->
  (target : Transitions initial targetFinal) ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source middleTrace ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq middleTrace target ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target
canonicalSortingDerivationAppend name key world error value protocol nameEq keyEq source source target FiniteAdjacentSwapDone later = later
canonicalSortingDerivationAppend name key world error value protocol nameEq keyEq source middleTrace target
  (FiniteAdjacentSwapStep source prefixTrace left right suffix orientation diamond result middleTrace rest) later =
    FiniteAdjacentSwapStep source prefixTrace left right suffix orientation diamond result target
      (canonicalSortingDerivationAppend name key world error value protocol nameEq keyEq
        (swappedTrace result) middleTrace target rest later)

||| Compose one authentic local result into the same current-state origin chain.
0 canonicalSortingReplayExtend :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  {pairFirst, pairMiddle, pairFinal : SystemState name key value world error} ->
  (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal (sortingCurrentFinal current)) ->
  AdjacentSwapOrientationEvidence left right ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  AdjacentSwapResult name key world error value protocol nameEq keyEq
    (sortingCurrentTrace current) prefixTrace left right suffix diamond ->
  CanonicalSortingReplayState name key world error value protocol nameEq keyEq original
canonicalSortingReplayExtend name key world error value protocol nameEq keyEq original current
  prefixTrace left right suffix orientation diamond result =
    MkCanonicalSortingReplayState (replayedFinal result) (swappedTrace result)
      (canonicalSortingDerivationAppend name key world error value protocol nameEq keyEq
        original (sortingCurrentTrace current) (swappedTrace result) (sortingReplayDerivation current)
        (FiniteAdjacentSwapStep (sortingCurrentTrace current) prefixTrace left right suffix orientation
          diamond result (swappedTrace result) FiniteAdjacentSwapDone))
      (swappedPremises result)
      (sameExternalOrchestrationTransitiveSpike nameEq (sortingCurrentExternal current)
        (swappedSameExternalInputs result))
      (relationalReplayEndpointTransitiveSpike nameEq keyEq _ (sortingCurrentFinal current)
        (replayedFinal result) (sortingCurrentEndpoint current) (swappedEndpoint result))

||| Execute the frozen splice at the state's own full bundle; no moved trace is accepted.
0 canonicalSortingReplaySwap :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  {pairFirst, pairMiddle, pairFinal : SystemState name key value world error} ->
  (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal (sortingCurrentFinal current)) ->
  (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix)) = sortingCurrentTrace current) ->
  AdjacentSwapOrientationEvidence left right ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  SameExternalOrchestration nameEq (MoreTransitions left (MoreTransitions right NoTransitions))
    (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)) ->
  CanonicalSortingReplayState name key world error value protocol nameEq keyEq original
canonicalSortingReplaySwap name key world error value protocol nameEq keyEq original current
  prefixTrace left right suffix decomposition orientation diamond pairExternal =
    canonicalSortingReplayExtend name key world error value protocol nameEq keyEq original current
      prefixTrace left right suffix orientation diamond
      (adjacentSwapSuffixSpike nameEq keyEq protocol (sortingCurrentTrace current) prefixTrace left right suffix
        decomposition (sortingCurrentPremises current) diamond pairExternal)

0 canonicalPaperActivationLifecycle :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {before, afterState : SystemState name key value world error} ->
  (transition : Transition before afterState) -> PaperActivationStep transition ->
  isLifecycleAction (transitionAction transition) = True
canonicalPaperActivationLifecycle name key world error value transition (PaperBeginStep action tag) = rewrite action in Refl
canonicalPaperActivationLifecycle name key world error value transition (PaperIterStep action tag) = rewrite action in Refl
canonicalPaperActivationLifecycle name key world error value transition (PaperFinishStep action tag) = rewrite action in Refl

0 canonicalRootChildInsertImpossible :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (root, child, parent : name) -> (rootComponent, childComponent : Component key value world error) ->
  (OInsert {name = name} root Root rootComponent = OInsert child (ChildOf parent) childComponent) -> Void
canonicalRootChildInsertImpossible _ _ _ _ _ _ _ _ _ _ Refl impossible

0 canonicalLifecycleInternal :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {before, afterState : SystemState name key value world error} ->
  (transition : Transition before afterState) -> isLifecycleAction (transitionAction transition) = True ->
  RootOrchestrationStep nameEq transition -> Void
canonicalLifecycleInternal name key world error value nameEq transition lifecycle (RootInsertStep action) =
  canonicalFalseNotTrue (trans (sym (cong isLifecycleAction action)) lifecycle)
canonicalLifecycleInternal name key world error value nameEq transition lifecycle (RootRetireStep fiber found parent action) =
  canonicalFalseNotTrue (trans (sym (cong isLifecycleAction action)) lifecycle)
canonicalLifecycleInternal name key world error value nameEq transition lifecycle (RootRemoveStep fiber found parent action) =
  canonicalFalseNotTrue (trans (sym (cong isLifecycleAction action)) lifecycle)

||| The sole root insertion stays the sole external input when hoisted across an activation.
0 canonicalRootInsertPairExternal :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle finalState) ->
  (root : name) -> (component : Component key value world error) ->
  PaperActivationStep left -> (transitionAction right = OInsert root Root component) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  SameExternalOrchestration nameEq (MoreTransitions left (MoreTransitions right NoTransitions))
    (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions))
canonicalRootInsertPairExternal name key world error value nameEq keyEq left right root component leftActivation rootAction diamond =
  SkipLeftInternal left (MoreTransitions right NoTransitions)
    (canonicalLifecycleInternal name key world error value nameEq left
      (canonicalPaperActivationLifecycle name key world error value left leftActivation))
    (MatchExternalInput (transitionAction right) right NoTransitions (RootInsertStep rootAction)
      (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)
      (RootInsertStep (trans (movedRightAction diamond) rootAction)) Refl (movedRightAction diamond)
      (SkipRightInternal (movedLeft diamond) NoTransitions
        (canonicalLifecycleInternal name key world error value nameEq (movedLeft diamond)
          (canonicalPaperActivationLifecycle name key world error value (movedLeft diamond)
            (movedLeftActivationBranch diamond leftActivation))) SameExternalOrchestrationEnd))

0 canonicalSortingPairAligned :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix)) = original) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions))
canonicalSortingPairAligned name key world error value protocol nameEq keyEq original prefixTrace left right suffix decomposition premises =
  fst (alignedAppendSplit (MoreTransitions left (MoreTransitions right NoTransitions)) suffix
    (snd (alignedAppendSplit prefixTrace (MoreTransitions left (MoreTransitions right suffix))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym decomposition) (replayAligned premises)))))

0 canonicalSortingPairSourceWellFormed :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix)) = original) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  registryWellFormed {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} @{keyEq} pairFirst = True
canonicalSortingPairSourceWellFormed name key world error value protocol nameEq keyEq original prefixTrace left right suffix decomposition premises =
  alignedTraceWellFormedEnd nameEq keyEq prefixTrace
    (fst (alignedAppendSplit prefixTrace (MoreTransitions left (MoreTransitions right suffix))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym decomposition) (replayAligned premises))))
    (replayInitialWellFormed premises)

0 canonicalSortingAppendRightOccurrence :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {first, middle, finalState, selectedBefore, selectedAfter : SystemState name key value world error} ->
  (left : Transitions first middle) -> (right : Transitions middle finalState) ->
  (selected : Transition selectedBefore selectedAfter) ->
  OccursIn selected right -> OccursIn selected (appendTransitions left right)
canonicalSortingAppendRightOccurrence name key world error value NoTransitions right selected occurs = occurs
canonicalSortingAppendRightOccurrence name key world error value (MoreTransitions head rest) right selected occurs =
  OccursLater (canonicalSortingAppendRightOccurrence name key world error value rest right selected occurs)

0 canonicalSortingPairIndependent :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix)) = original) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  TraceIndependent name key world error value keyEq (MoreTransitions left (MoreTransitions right NoTransitions))
canonicalSortingPairIndependent name key world error value protocol nameEq keyEq original prefixTrace left right suffix decomposition premises =
  traceIndependentUnderEmbedding
    (\transition, occurs => replace {p = OccursIn transition} decomposition
      (canonicalSortingAppendRightOccurrence name key world error value prefixTrace
        (MoreTransitions left (MoreTransitions right suffix)) transition
        (appendLeftOccurrenceEmbedding (MoreTransitions left (MoreTransitions right NoTransitions)) suffix transition occurs)))
    (replayIndependent premises)

||| Derive the actual A/O diamond from a reached bundle and a distinct root insertion.
||| Early applicability, alignment and parent exclusion are produced, not extra caller premises.
0 canonicalRootInsertHoistDiamond :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix)) = original) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  (root : name) -> (component : Component key value world error) ->
  PaperActivationStep left -> (transitionAction right = OInsert root Root component) ->
  Not (transitionActor left = root) ->
  LocalRelationalDiamond name key world error value nameEq keyEq left right
canonicalRootInsertHoistDiamond name key world error value protocol nameEq keyEq original prefixTrace left right suffix
  decomposition premises root component leftActivation rootAction different =
    activationOrchestrationDiamondSpike nameEq keyEq left right
      (canonicalSortingPairAligned name key world error value protocol nameEq keyEq original prefixTrace left right suffix decomposition premises)
      leftActivation (PaperInsertStep rootAction)
      (\same => different (trans same
        (trans (canonicalTransitionActorActionOwner right) (cong actionOwner rootAction))))
      (\child, parent, childComponent, childAction, actorSame =>
        canonicalRootChildInsertImpossible name key world error value root child parent component childComponent
          (trans (sym rootAction) childAction))
      (canonicalSortingPairSourceWellFormed name key world error value protocol nameEq keyEq original prefixTrace left right suffix decomposition premises)
      (canonicalSortingPairIndependent name key world error value protocol nameEq keyEq original prefixTrace left right suffix decomposition premises)

||| One root-hoist result owns the diamond, replay and exact moved root action together.
record CanonicalRootInsertionHoist
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error}
  (original : Transitions initial originalFinal) (prefixTrace : Transitions initial pairFirst)
  (left : Transition pairFirst pairMiddle) (right : Transition pairMiddle pairFinal)
  (suffix : Transitions pairFinal originalFinal) (root : name) (component : Component key value world error) where
  constructor MkCanonicalRootInsertionHoist
  rootHoistDiamond : LocalRelationalDiamond name key world error value nameEq keyEq left right
  rootHoistResult : AdjacentSwapResult name key world error value protocol nameEq keyEq
    original prefixTrace left right suffix rootHoistDiamond
  0 rootHoistedAction : (transitionAction (movedRight rootHoistDiamond) = OInsert root Root component)

0 canonicalRootInsertionHoistFromDiamond :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix)) = original) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  (root : name) -> (component : Component key value world error) ->
  PaperActivationStep left -> (transitionAction right = OInsert root Root component) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component
canonicalRootInsertionHoistFromDiamond name key world error value protocol nameEq keyEq original prefixTrace left right suffix
  decomposition premises root component leftActivation rootAction diamond =
    MkCanonicalRootInsertionHoist diamond
      (adjacentSwapSuffixSpike nameEq keyEq protocol original prefixTrace left right suffix decomposition premises diamond
        (canonicalRootInsertPairExternal name key world error value nameEq keyEq left right root component leftActivation rootAction diamond))
      (trans (movedRightAction diamond) rootAction)

||| A genuine nontrivial root insertion hoist, with no supplied target, diamond or external-order proof.
0 canonicalRootInsertionHoist :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix)) = original) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  (root : name) -> (component : Component key value world error) ->
  PaperActivationStep left -> (transitionAction right = OInsert root Root component) ->
  Not (transitionActor left = root) ->
  CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component
canonicalRootInsertionHoist name key world error value protocol nameEq keyEq original prefixTrace left right suffix
  decomposition premises root component leftActivation rootAction different =
    canonicalRootInsertionHoistFromDiamond name key world error value protocol nameEq keyEq original prefixTrace left right suffix
      decomposition premises root component leftActivation rootAction
      (canonicalRootInsertHoistDiamond name key world error value protocol nameEq keyEq original prefixTrace left right suffix
        decomposition premises root component leftActivation rootAction different)

||| Locate the moved root at the exact producer-owned prefix in the returned trace.
0 canonicalHoistedRootOccurrence :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) -> (root : name) -> (component : Component key value world error) ->
  (hoist : CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component) ->
  LocatedActionOccurrence (OInsert root Root component) (swappedTrace (rootHoistResult hoist))
canonicalHoistedRootOccurrence name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component hoist =
  MkLocatedActionOccurrence _ _ prefixTrace (movedRight (rootHoistDiamond hoist))
    (MoreTransitions (movedLeft (rootHoistDiamond hoist)) (replayedSuffix (rootHoistResult hoist)))
    (rootHoistedAction hoist) (sym (swappedDecomposition (rootHoistResult hoist)))

0 canonicalHoistedRootOrdinal :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) -> (root : name) -> (component : Component key value world error) ->
  (hoist : CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component) ->
  (locatedActionOrdinal (canonicalHoistedRootOccurrence name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component hoist) = transitionCount prefixTrace)
canonicalHoistedRootOrdinal name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component hoist = Refl

0 canonicalOriginalHoistedRootOccurrence :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) -> (root : name) -> (component : Component key value world error) ->
  (hoist : CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component) ->
  LocatedActionOccurrence (OInsert root Root component) original
canonicalOriginalHoistedRootOccurrence name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component hoist =
  MkLocatedActionOccurrence _ _ (appendTransitions prefixTrace (MoreTransitions left NoTransitions)) right suffix
    (trans (sym (movedRightAction (rootHoistDiamond hoist))) (rootHoistedAction hoist))
    (trans (appendTransitionsAssociative prefixTrace (MoreTransitions left NoTransitions) (MoreTransitions right suffix))
      (originalDecomposition (rootHoistResult hoist)))

0 canonicalSortingPrefixSnocCount :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {initial, before, afterState : SystemState name key value world error} ->
  (prefixTrace : Transitions initial before) -> (transition : Transition before afterState) ->
  transitionCount (appendTransitions prefixTrace (MoreTransitions transition NoTransitions)) = S (transitionCount prefixTrace)
canonicalSortingPrefixSnocCount name key world error value NoTransitions transition = Refl
canonicalSortingPrefixSnocCount name key world error value (MoreTransitions head rest) transition =
  cong S (canonicalSortingPrefixSnocCount name key world error value rest transition)

||| An actual hoisted root moves left by exactly one ordinal, not merely to an equal endpoint.
0 canonicalRootHoistMovesOneOrdinal :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) -> (root : name) -> (component : Component key value world error) ->
  (hoist : CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component) ->
  (S (locatedActionOrdinal (canonicalHoistedRootOccurrence name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component hoist)) =
    locatedActionOrdinal (canonicalOriginalHoistedRootOccurrence name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component hoist))
canonicalRootHoistMovesOneOrdinal name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component hoist =
  sym (canonicalSortingPrefixSnocCount name key world error value prefixTrace left)

0 canonicalRootHoistNonempty :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) -> (root : name) -> (component : Component key value world error) ->
  (hoist : CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component) ->
  PaperActivationStep left ->
  NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    original (swappedTrace (rootHoistResult hoist))
canonicalRootHoistNonempty name key world error value protocol nameEq keyEq original prefixTrace left right suffix root component hoist leftActivation =
  NonEmptyAdjacentSwap original prefixTrace left right suffix
    (AdjacentActivationOrchestration left right leftActivation
      (PaperInsertStep (trans (sym (movedRightAction (rootHoistDiamond hoist))) (rootHoistedAction hoist))))
    (rootHoistDiamond hoist) (rootHoistResult hoist) (swappedTrace (rootHoistResult hoist)) FiniteAdjacentSwapDone

0 canonicalSortingAcceptRootHoist :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  {pairFirst, pairMiddle, pairFinal : SystemState name key value world error} ->
  (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal (sortingCurrentFinal current)) ->
  (root : name) -> (component : Component key value world error) -> PaperActivationStep left ->
  CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq
    (sortingCurrentTrace current) prefixTrace left right suffix root component ->
  CanonicalSortingReplayState name key world error value protocol nameEq keyEq original
canonicalSortingAcceptRootHoist name key world error value protocol nameEq keyEq original current
  prefixTrace left right suffix root component leftActivation hoist =
    canonicalSortingReplayExtend name key world error value protocol nameEq keyEq original current
      prefixTrace left right suffix
      (AdjacentActivationOrchestration left right leftActivation
        (PaperInsertStep (trans (sym (movedRightAction (rootHoistDiamond hoist))) (rootHoistedAction hoist))))
      (rootHoistDiamond hoist) (rootHoistResult hoist)

0 canonicalSortingHoistRoot :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  {pairFirst, pairMiddle, pairFinal : SystemState name key value world error} ->
  (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal (sortingCurrentFinal current)) ->
  (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix)) = sortingCurrentTrace current) ->
  (root : name) -> (component : Component key value world error) -> PaperActivationStep left ->
  (transitionAction right = OInsert root Root component) -> Not (transitionActor left = root) ->
  CanonicalSortingReplayState name key world error value protocol nameEq keyEq original
canonicalSortingHoistRoot name key world error value protocol nameEq keyEq original current
  prefixTrace left right suffix decomposition root component leftActivation rootAction different =
    canonicalSortingAcceptRootHoist name key world error value protocol nameEq keyEq original current
      prefixTrace left right suffix root component leftActivation
      (canonicalRootInsertionHoist name key world error value protocol nameEq keyEq
        (sortingCurrentTrace current) prefixTrace left right suffix decomposition (sortingCurrentPremises current)
        root component leftActivation rootAction different)

0 canonicalSortingLifecycleActiveSame :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  {left, right : Lifecycle key value world error name deps provision} ->
  LifecycleControlRelated left right -> isActive left = isActive right
canonicalSortingLifecycleActiveSame name key world error value (InactiveControls outcome) = Refl
canonicalSortingLifecycleActiveSame name key world error value (ReloadingControls remaining accumulator view) = Refl
canonicalSortingLifecycleActiveSame name key world error value (ActiveControls accumulator view) = Refl
canonicalSortingLifecycleActiveSame name key world error value (UnloadingControls accumulator view outcome) = Refl

0 canonicalSortingFiberActiveSame :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {left, right : Fiber name key value world error} -> FiberControlRelated left right ->
  isActive (fiberLifecycle left) = isActive (fiberLifecycle right)
canonicalSortingFiberActiveSame name key world error value
  (FibersControlRelated leftParent rightParent leftRetired rightRetired leftTable rightTable
    leftLifecycle rightLifecycle parentSame retiredSame lifecycleSame) =
      canonicalSortingLifecycleActiveSame name key world error value lifecycleSame

0 canonicalSortingFiberComponentSame :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {left, right : Fiber name key value world error} -> FiberControlRelated left right ->
  fiberComponent left = fiberComponent right
canonicalSortingFiberComponentSame name key world error value
  (FibersControlRelated leftParent rightParent leftRetired rightRetired leftTable rightTable
    leftLifecycle rightLifecycle parentSame retiredSame lifecycleSame) = Refl

0 canonicalSortingFiberParentSame :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {left, right : Fiber name key value world error} -> FiberControlRelated left right ->
  fiberParent left = fiberParent right
canonicalSortingFiberParentSame name key world error value
  (FibersControlRelated leftParent rightParent leftRetired rightRetired leftTable rightTable
    leftLifecycle rightLifecycle parentSame retiredSame lifecycleSame) = parentSame

0 canonicalSortingSupportFromRelatedActive :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (source, target : SystemState name key value world error) -> (selected : name) ->
  (rankView : CanonicalActiveRank name key world error value protocol nameEq source selected) ->
  ForeignRelatedFiberFound name key world error value nameEq selected (registry source) (registry target) (activeRankFiber rankView) ->
  SupportMatchesActive nameEq keyEq target ->
  isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected target = True
canonicalSortingSupportFromRelatedActive name key world error value protocol nameEq keyEq source target selected rankView related targetMatches =
  trans (targetMatches selected)
    (trans (canonicalSupportedActiveAtFound name key world error value nameEq target selected
      (foreignRelatedFiber related) (foreignRelatedFound related))
      (trans (sym (canonicalSortingFiberActiveSame name key world error value (foreignRelatedControl related)))
        (activeRankActive rankView)))

0 canonicalSortingSupportFromActiveRank :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (source, target : SystemState name key value world error) -> (selected : name) ->
  CanonicalActiveRank name key world error value protocol nameEq source selected ->
  ControlEquivalent name key world error value nameEq source target -> SupportMatchesActive nameEq keyEq target ->
  isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected target = True
canonicalSortingSupportFromActiveRank name key world error value protocol nameEq keyEq source target selected rankView controls targetMatches =
  canonicalSortingSupportFromRelatedActive name key world error value protocol nameEq keyEq source target selected rankView
    (foreignControlLookupFound {name = name} {key = key} {value = value} {world = world} {error = error}
      nameEq selected (registry source) (registry target) (activeRankFiber rankView) (activeRankFound rankView)
      (controlPointwise controls selected)) targetMatches

||| Full no-withdrawal control equivalence transports support truth; not the refuted deletion transfer.
0 canonicalSortingSupportTrueForward :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (source, target : SystemState name key value world error) ->
  RegistryProtocolRanked protocol nameEq source -> SupportMatchesActive nameEq keyEq source ->
  SupportMatchesActive nameEq keyEq target -> ControlEquivalent name key world error value nameEq source target ->
  (selected : name) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected source = True) ->
  isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected target = True
canonicalSortingSupportTrueForward name key world error value protocol nameEq keyEq source target ranked sourceMatches targetMatches controls selected supported =
  canonicalSortingSupportFromActiveRank name key world error value protocol nameEq keyEq source target selected
    (canonicalSupportedRank name key world error value protocol nameEq keyEq source selected supported sourceMatches ranked)
    controls targetMatches

0 canonicalSortingPrecedenceFromFibers :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (source, target : SystemState name key value world error) -> (lower, upper : name) ->
  (edge : PrecedenceEdge nameEq lower upper source) ->
  ForeignRelatedFiberFound name key world error value nameEq lower (registry source) (registry target) (providerFiber edge) ->
  ForeignRelatedFiberFound name key world error value nameEq upper (registry source) (registry target) (consumerFiber edge) ->
  PrecedenceEdge nameEq lower upper target
canonicalSortingPrecedenceFromFibers name key world error value nameEq source target lower upper edge lowerTarget upperTarget =
  MkPrecedenceEdge (edgeKey edge) (foreignRelatedFiber lowerTarget) (foreignRelatedFiber upperTarget)
    (foreignRelatedFound lowerTarget) (foreignRelatedFound upperTarget)
    (replace {p = \component => Elem (edgeKey edge) (dependencies (componentProvisions component))}
      (canonicalSortingFiberComponentSame name key world error value (foreignRelatedControl lowerTarget)) (providerDeclares edge))
    (replace {p = \component => Elem (edgeKey edge) (dependencies (componentDependencies component))}
      (canonicalSortingFiberComponentSame name key world error value (foreignRelatedControl upperTarget)) (consumerDeclares edge))

0 canonicalSortingPrecedenceForward :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (source, target : SystemState name key value world error) -> ControlEquivalent name key world error value nameEq source target ->
  (lower, upper : name) -> PrecedenceEdge nameEq lower upper source -> PrecedenceEdge nameEq lower upper target
canonicalSortingPrecedenceForward name key world error value nameEq source target controls lower upper edge =
  canonicalSortingPrecedenceFromFibers name key world error value nameEq source target lower upper edge
    (foreignControlLookupFound {name = name} {key = key} {value = value} {world = world} {error = error}
      nameEq lower (registry source) (registry target) (providerFiber edge) (providerFound edge) (controlPointwise controls lower))
    (foreignControlLookupFound {name = name} {key = key} {value = value} {world = world} {error = error}
      nameEq upper (registry source) (registry target) (consumerFiber edge) (consumerFound edge) (controlPointwise controls upper))

0 canonicalSortingParentFromFiber :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (source, target : SystemState name key value world error) -> (parent, child : name) ->
  (edge : ParentSupportEdge nameEq parent child source) ->
  ForeignRelatedFiberFound name key world error value nameEq child (registry source) (registry target) (childFiber edge) ->
  ParentSupportEdge nameEq parent child target
canonicalSortingParentFromFiber name key world error value nameEq source target parent child edge targetChild =
  MkParentSupportEdge (foreignRelatedFiber targetChild) (foreignRelatedFound targetChild)
    (trans (sym (canonicalSortingFiberParentSame name key world error value (foreignRelatedControl targetChild))) (childParent edge))

0 canonicalSortingParentForward :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (source, target : SystemState name key value world error) -> ControlEquivalent name key world error value nameEq source target ->
  (parent, child : name) -> ParentSupportEdge nameEq parent child source -> ParentSupportEdge nameEq parent child target
canonicalSortingParentForward name key world error value nameEq source target controls parent child edge =
  canonicalSortingParentFromFiber name key world error value nameEq source target parent child edge
    (foreignControlLookupFound {name = name} {key = key} {value = value} {world = world} {error = error}
      nameEq child (registry source) (registry target) (childFiber edge) (childFound edge) (controlPointwise controls child))

0 canonicalSortingSupportEdgeForward :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (source, target : SystemState name key value world error) -> ControlEquivalent name key world error value nameEq source target ->
  (lower, upper : name) -> SupportEdge nameEq source lower upper -> SupportEdge nameEq target lower upper
canonicalSortingSupportEdgeForward name key world error value nameEq source target controls lower upper (SupportPrecedence edge) =
  SupportPrecedence (canonicalSortingPrecedenceForward name key world error value nameEq source target controls lower upper edge)
canonicalSortingSupportEdgeForward name key world error value nameEq source target controls lower upper (SupportParent edge) =
  SupportParent (canonicalSortingParentForward name key world error value nameEq source target controls lower upper edge)

0 canonicalSortingSupportPathForward :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (source, target : SystemState name key value world error) -> ControlEquivalent name key world error value nameEq source target ->
  (lower, upper : name) -> SupportPath nameEq source lower upper -> SupportPath nameEq target lower upper
canonicalSortingSupportPathForward name key world error value nameEq source target controls lower upper (SupportPathOne edge) =
  SupportPathOne (canonicalSortingSupportEdgeForward name key world error value nameEq source target controls lower upper edge)
canonicalSortingSupportPathForward name key world error value nameEq source target controls lower upper (SupportPathMore edge rest) =
  SupportPathMore (canonicalSortingSupportEdgeForward name key world error value nameEq source target controls lower _ edge)
    (canonicalSortingSupportPathForward name key world error value nameEq source target controls _ upper rest)

||| Transport the SAME fixed list through a no-withdrawal replay, not an arbitrary deletion.
0 canonicalSortingFixedLinearization :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (source, target : SystemState name key value world error) ->
  RegistryProtocolRanked protocol nameEq source -> RegistryProtocolRanked protocol nameEq target ->
  SupportMatchesActive nameEq keyEq source -> SupportMatchesActive nameEq keyEq target ->
  ControlEquivalent name key world error value nameEq source target -> (order : List name) ->
  LinearizesSupport name key world error value nameEq keyEq source order ->
  LinearizesSupport name key world error value nameEq keyEq target order
canonicalSortingFixedLinearization name key world error value protocol nameEq keyEq source target
  sourceRanked targetRanked sourceMatches targetMatches controls order linearization =
    MkLinearizesSupport (orderUnique linearization)
      (\selected, present => canonicalSortingSupportTrueForward name key world error value protocol nameEq keyEq
        source target sourceRanked sourceMatches targetMatches controls selected (orderSound linearization selected present))
      (\selected, supported => orderComplete linearization selected
        (canonicalSortingSupportTrueForward name key world error value protocol nameEq keyEq target source
          targetRanked targetMatches sourceMatches (controlEquivalentSymmetric controls) selected supported))
      (\lower, upper, path, lowerIn, upperIn => supportPathsOrdered linearization lower upper
        (canonicalSortingSupportPathForward name key world error value nameEq target source
          (controlEquivalentSymmetric controls) lower upper path) lowerIn upperIn)

||| A single action admitted inside one actor's contiguous activation block.
||| This is only structural membership, never an applicability assumption.
data CanonicalWorkActorStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (selected : name) -> (step : Transition before afterState) -> Type where
  CanonicalWorkLifecycle :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {before, afterState : SystemState name key value world error} ->
    {selected : name} -> {step : Transition before afterState} ->
    (0 lifecycle : isLifecycleAction (transitionAction step) = True) ->
    (0 actor : transitionActor step = selected) -> CanonicalWorkActorStep selected step
  CanonicalWorkRegistration :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {before, afterState : SystemState name key value world error} ->
    {selected, child : name} -> {component : Component key value world error} ->
    {step : Transition before afterState} ->
    (0 action : transitionAction step = OInsert child (ChildOf selected) component) ->
    CanonicalWorkActorStep selected step

0 canonicalWorkClassifyActor :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (selected : name) ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> Dec (CanonicalWorkActorStep selected step)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (OInsert child Root component) tag checked) =
  No (\member => case member of
    CanonicalWorkLifecycle lifecycle actor => case lifecycle of Refl impossible
    CanonicalWorkRegistration action => case action of Refl impossible)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (OInsert child (ChildOf parent) component) tag checked) =
  case decEq @{nameEq} parent selected of
    Yes same => Yes (CanonicalWorkRegistration (cong (\actual => OInsert child (ChildOf actual) component) same))
    No different => No (\member => case member of
      CanonicalWorkLifecycle lifecycle actor => case lifecycle of Refl impossible
      CanonicalWorkRegistration action => case action of Refl => different Refl)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (ORetire actor) tag checked) =
  No (\member => case member of
    CanonicalWorkLifecycle lifecycle same => case lifecycle of Refl impossible
    CanonicalWorkRegistration action => case action of Refl impossible)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (ORemove actor) tag checked) =
  No (\member => case member of
    CanonicalWorkLifecycle lifecycle same => case lifecycle of Refl impossible
    CanonicalWorkRegistration action => case action of Refl impossible)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (LBegin actor) tag checked) =
  case decEq @{nameEq} actor selected of
    Yes same => Yes (CanonicalWorkLifecycle Refl same)
    No different => No (\member => case member of
      CanonicalWorkLifecycle lifecycle same => different same
      CanonicalWorkRegistration action => case action of Refl impossible)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (LAdvance actor) tag checked) =
  case decEq @{nameEq} actor selected of
    Yes same => Yes (CanonicalWorkLifecycle Refl same)
    No different => No (\member => case member of
      CanonicalWorkLifecycle lifecycle same => different same
      CanonicalWorkRegistration action => case action of Refl impossible)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (LDivert actor) tag checked) =
  case decEq @{nameEq} actor selected of
    Yes same => Yes (CanonicalWorkLifecycle Refl same)
    No different => No (\member => case member of
      CanonicalWorkLifecycle lifecycle same => different same
      CanonicalWorkRegistration action => case action of Refl impossible)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (LLeave actor) tag checked) =
  case decEq @{nameEq} actor selected of
    Yes same => Yes (CanonicalWorkLifecycle Refl same)
    No different => No (\member => case member of
      CanonicalWorkLifecycle lifecycle same => different same
      CanonicalWorkRegistration action => case action of Refl impossible)
canonicalWorkClassifyActor name key world error value nameEq selected (Fired stepNameEq stepKeyEq (LUnload actor) tag checked) =
  case decEq @{nameEq} actor selected of
    Yes same => Yes (CanonicalWorkLifecycle Refl same)
    No different => No (\member => case member of
      CanonicalWorkLifecycle lifecycle same => different same
      CanonicalWorkRegistration action => case action of Refl impossible)

||| Maximal-prefix stopping evidence is tied to the actual remaining trace.
data CanonicalWorkActorBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  (selected : name) -> Transitions first finalState -> Type where
  CanonicalWorkBoundaryEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {state : SystemState name key value world error} -> {selected : name} ->
    CanonicalWorkActorBoundary selected (NoTransitions {state})
  CanonicalWorkBoundaryBlocked :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, middle, finalState : SystemState name key value world error} ->
    {selected : name} -> (step : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    (0 foreign : Not (CanonicalWorkActorStep selected step)) ->
    CanonicalWorkActorBoundary selected (MoreTransitions step rest)

||| The structural scan simultaneously owns its actual pieces, actor proof,
||| boundary and exact count equation; no existential state equality is guessed.
record CanonicalWorkActorPrefix
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (selected : name)
  {first, finalState : SystemState name key value world error}
  (trace : Transitions first finalState) where
  constructor MkCanonicalWorkActorPrefix
  workPrefixEnd : SystemState name key value world error
  workActorPrefix : Transitions first workPrefixEnd
  workActorRest : Transitions workPrefixEnd finalState
  0 workPrefixActorCore : ActorLifecycleCore nameEq selected workActorPrefix
  0 workPrefixDecomposition : appendTransitions workActorPrefix workActorRest = trace
  0 workPrefixCountSplit : transitionCount workActorPrefix + transitionCount workActorRest = transitionCount trace
  0 workPrefixBoundary : CanonicalWorkActorBoundary selected workActorRest

0 canonicalWorkActorPrefixCons :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {nameEq : DecEq name} -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (step : Transition first middle) -> (rest : Transitions middle finalState) ->
  CanonicalWorkActorStep selected step ->
  CanonicalWorkActorPrefix name key world error value nameEq selected rest ->
  CanonicalWorkActorPrefix name key world error value nameEq selected (MoreTransitions step rest)
canonicalWorkActorPrefixCons name key world error value selected step rest (CanonicalWorkLifecycle lifecycle actor) tail =
  MkCanonicalWorkActorPrefix (workPrefixEnd tail) (MoreTransitions step (workActorPrefix tail)) (workActorRest tail)
    (CoreLifecycleStep step (workActorPrefix tail) lifecycle actor (workPrefixActorCore tail))
    (cong (MoreTransitions step) (workPrefixDecomposition tail))
    (cong S (workPrefixCountSplit tail)) (workPrefixBoundary tail)
canonicalWorkActorPrefixCons name key world error value selected step rest (CanonicalWorkRegistration action) tail =
  MkCanonicalWorkActorPrefix (workPrefixEnd tail) (MoreTransitions step (workActorPrefix tail)) (workActorRest tail)
    (CoreYieldedRegistrationStep step (workActorPrefix tail) action (workPrefixActorCore tail))
    (cong (MoreTransitions step) (workPrefixDecomposition tail))
    (cong S (workPrefixCountSplit tail)) (workPrefixBoundary tail)

||| Strictly structural/decreasing scan of the real trace, not supplied pieces.
0 canonicalWorkScanActorPrefix :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  CanonicalWorkActorPrefix name key world error value nameEq selected trace
canonicalWorkScanActorPrefix name key world error value nameEq selected NoTransitions =
  MkCanonicalWorkActorPrefix _ NoTransitions NoTransitions CoreLifecycleEnd Refl Refl CanonicalWorkBoundaryEnd
canonicalWorkScanActorPrefix name key world error value nameEq selected (MoreTransitions step rest) =
  case canonicalWorkClassifyActor name key world error value nameEq selected step of
    Yes owned => canonicalWorkActorPrefixCons name key world error value selected step rest owned
      (canonicalWorkScanActorPrefix name key world error value nameEq selected rest)
    No foreign => MkCanonicalWorkActorPrefix _ NoTransitions (MoreTransitions step rest)
      CoreLifecycleEnd Refl Refl (CanonicalWorkBoundaryBlocked step rest foreign)

0 canonicalWorkNoLifecycleCons :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (step : Transition first middle) -> (rest : Transitions middle finalState) ->
  (isLifecycleAction (transitionAction step) = True -> Not (transitionActor step = selected)) ->
  Dec (NoLifecycleBy selected rest) -> Dec (NoLifecycleBy selected (MoreTransitions step rest))
canonicalWorkNoLifecycleCons name key world error value selected step rest excluded (Yes tail) =
  Yes (NoLifecycleByStep step rest excluded tail)
canonicalWorkNoLifecycleCons name key world error value selected step rest excluded (No notTail) =
  No (\whole => case whole of NoLifecycleByStep head tail headExcluded tailExcluded => notTail tailExcluded)

0 canonicalWorkDecNoLifecycle :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) -> Dec (NoLifecycleBy selected trace)
canonicalWorkDecNoLifecycle name key world error value nameEq selected NoTransitions = Yes NoLifecycleByEnd
canonicalWorkDecNoLifecycle name key world error value nameEq selected (MoreTransitions step rest) =
  case decEq (isLifecycleAction (transitionAction step)) True of
    No notLifecycle => canonicalWorkNoLifecycleCons name key world error value selected step rest
      (\lifecycle, same => notLifecycle lifecycle)
      (canonicalWorkDecNoLifecycle name key world error value nameEq selected rest)
    Yes lifecycle => case decEq @{nameEq} (transitionActor step) selected of
      No different => canonicalWorkNoLifecycleCons name key world error value selected step rest
        (\isLife => different) (canonicalWorkDecNoLifecycle name key world error value nameEq selected rest)
      Yes same => No (\whole => case whole of
        NoLifecycleByStep head tail excluded tailExcluded => excluded lifecycle same)

0 canonicalWorkInstalledPrefix :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (prefixTrace : Transitions first middle) -> (suffix : Transitions middle finalState) ->
  InstalledTrace name key world error value nameEq keyEq selected (appendTransitions prefixTrace suffix) ->
  InstalledTrace name key world error value nameEq keyEq selected prefixTrace
canonicalWorkInstalledPrefix name key world error value nameEq keyEq selected NoTransitions suffix installed =
  InstalledEnd (installedTraceStart installed)
canonicalWorkInstalledPrefix name key world error value nameEq keyEq selected (MoreTransitions _ rest) suffix
  (InstalledStep action tag checked _ sourceInstalled tailInstalled) =
    InstalledStep action tag checked rest sourceInstalled
      (canonicalWorkInstalledPrefix name key world error value nameEq keyEq selected rest suffix tailInstalled)

||| Construct the contiguous block from actual scanned pieces. It does not
||| receive a block, target state, target trace, or final schedule from a caller.
0 canonicalWorkBlockFromPrefix :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
  NoLifecycleBy selected (workActorRest scanned) ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected trace
canonicalWorkBlockFromPrefix name key world error value nameEq keyEq selected trace episode scanned noLater =
  MkLocatedOpenEpisodeBlock (openPreStart episode) (openStart episode) (workPrefixEnd scanned)
    (openPrefix episode) (openBegin episode) (workActorPrefix scanned)
    (canonicalWorkInstalledPrefix name key world error value nameEq keyEq selected (workActorPrefix scanned) (workActorRest scanned)
      (replace {p = InstalledTrace name key world error value nameEq keyEq selected}
        (sym (workPrefixDecomposition scanned)) (openInstalled episode)))
    (ActorWithoutForcedRoots (workActorPrefix scanned) (workPrefixActorCore scanned)) (workActorRest scanned) (openNoEarlierLifecycle episode) noLater (openActiveAtFinal episode)
    (trans (cong (\body => appendTransitions (openPrefix episode)
      (MoreTransitions (beginTransition (openBegin episode)) body)) (workPrefixDecomposition scanned)) (openDecomposition episode))

||| A ready branch owns scanned pieces plus checked no-later-lifecycle evidence;
||| its block is DERIVED by canonicalWorkBlockFromPrefix, never supplied here.
||| The other branch retains a genuine remaining grouping obligation.
data CanonicalWorkOpenInspection :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace -> Type where
  CanonicalWorkOpenReady :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
    {initial, finalState : SystemState name key value world error} ->
    {trace : Transitions initial finalState} ->
    {episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace} ->
    (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
    (0 noLater : NoLifecycleBy selected (workActorRest scanned)) ->
    CanonicalWorkOpenInspection name key world error value nameEq keyEq selected trace episode
  CanonicalWorkOpenInterleaved :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
    {initial, finalState : SystemState name key value world error} ->
    {trace : Transitions initial finalState} ->
    {episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace} ->
    (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
    (0 laterRemains : Not (NoLifecycleBy selected (workActorRest scanned))) ->
    CanonicalWorkOpenInspection name key world error value nameEq keyEq selected trace episode

0 canonicalWorkInspectScanned :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode) ->
  CanonicalWorkOpenInspection name key world error value nameEq keyEq selected trace episode
canonicalWorkInspectScanned name key world error value nameEq keyEq selected trace episode scanned =
  case canonicalWorkDecNoLifecycle name key world error value nameEq selected (workActorRest scanned) of
    Yes noLater => CanonicalWorkOpenReady scanned noLater
    No laterRemains => CanonicalWorkOpenInterleaved scanned laterRemains

||| Actual finite episode inspection: no caller-provided prefix or block.
public export
0 canonicalWorkInspectOpenEpisode :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  CanonicalWorkOpenInspection name key world error value nameEq keyEq selected trace episode
canonicalWorkInspectOpenEpisode name key world error value nameEq keyEq selected trace episode =
  canonicalWorkInspectScanned name key world error value nameEq keyEq selected trace episode
    (canonicalWorkScanActorPrefix name key world error value nameEq selected (openInside episode))

||| Exact half-open range of a PRODUCED block; both counts are authenticated
||| against that same block's existential trace pieces.
record CanonicalWorkCompletedBlock
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (selected : name)
  {initial, finalState : SystemState name key value world error}
  (trace : Transitions initial finalState) where
  constructor MkCanonicalWorkCompletedBlock
  workCompletedBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected trace
  workRangeStart : Nat
  workRangeSize : Nat
  0 workRangeStartExact : transitionCount (traceBeforeBlock workCompletedBlock) = workRangeStart
  0 workRangeSizeExact : S (transitionCount (blockBody workCompletedBlock)) = workRangeSize

0 canonicalWorkCompleteBlock :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
  NoLifecycleBy selected (workActorRest scanned) ->
  CanonicalWorkCompletedBlock name key world error value nameEq keyEq selected trace
canonicalWorkCompleteBlock name key world error value nameEq keyEq selected trace episode scanned noLater =
  MkCanonicalWorkCompletedBlock
    (canonicalWorkBlockFromPrefix name key world error value nameEq keyEq selected trace episode scanned noLater)
    (transitionCount (openPrefix episode)) (S (transitionCount (workActorPrefix scanned))) Refl Refl

||| Decreasing inspection worklist. Ready nodes own actual produced blocks AND
||| ordered, nonoverlapping numeric ranges; a blocked node explicitly retains
||| the next unresolved grouping/order obligation. This is NOT a sorter.
data CanonicalWorklistInspection :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (pending : List name) -> (minimumStart : Nat) -> Type where
  CanonicalWorklistEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} ->
    {trace : Transitions initial finalState} ->
    {minimumStart : Nat} ->
    CanonicalWorklistInspection name key world error value nameEq keyEq trace [] minimumStart
  CanonicalWorklistReady :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} ->
    {trace : Transitions initial finalState} ->
    {selected : name} -> {remaining : List name} -> {minimumStart : Nat} ->
    (completed : CanonicalWorkCompletedBlock name key world error value nameEq keyEq selected trace) ->
    (0 startsAfter : LTE minimumStart (workRangeStart completed)) ->
    CanonicalWorklistInspection name key world error value nameEq keyEq trace remaining
      (workRangeStart completed + workRangeSize completed) ->
    CanonicalWorklistInspection name key world error value nameEq keyEq trace (selected :: remaining) minimumStart
  CanonicalWorklistNeedsGrouping :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} ->
    {trace : Transitions initial finalState} ->
    {selected : name} -> {remaining : List name} -> {minimumStart : Nat} ->
    (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
    (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
    (0 laterRemains : Not (NoLifecycleBy selected (workActorRest scanned))) ->
    CanonicalWorklistInspection name key world error value nameEq keyEq trace (selected :: remaining) minimumStart
  CanonicalWorklistNeedsOrdering :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} ->
    {trace : Transitions initial finalState} ->
    {selected : name} -> {remaining : List name} -> {minimumStart : Nat} ->
    (completed : CanonicalWorkCompletedBlock name key world error value nameEq keyEq selected trace) ->
    (0 startsTooEarly : Not (LTE minimumStart (workRangeStart completed))) ->
    CanonicalWorklistInspection name key world error value nameEq keyEq trace (selected :: remaining) minimumStart

0 canonicalWorkContinueCompleted :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (selected : name) ->
  (remaining : List name) -> (minimumStart : Nat) ->
  (completed : CanonicalWorkCompletedBlock name key world error value nameEq keyEq selected trace) ->
  ((nextMinimum : Nat) -> CanonicalWorklistInspection name key world error value nameEq keyEq trace remaining nextMinimum) ->
  CanonicalWorklistInspection name key world error value nameEq keyEq trace (selected :: remaining) minimumStart
canonicalWorkContinueCompleted name key world error value nameEq keyEq trace selected remaining minimumStart completed later =
  case isLTE minimumStart (workRangeStart completed) of
    Yes startsAfter => CanonicalWorklistReady completed startsAfter (later (workRangeStart completed + workRangeSize completed))
    No startsTooEarly => CanonicalWorklistNeedsOrdering completed startsTooEarly

0 canonicalWorkContinueInspection :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (selected : name) ->
  (remaining : List name) -> (minimumStart : Nat) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  CanonicalWorkOpenInspection name key world error value nameEq keyEq selected trace episode ->
  ((nextMinimum : Nat) -> CanonicalWorklistInspection name key world error value nameEq keyEq trace remaining nextMinimum) ->
  CanonicalWorklistInspection name key world error value nameEq keyEq trace (selected :: remaining) minimumStart
canonicalWorkContinueInspection name key world error value nameEq keyEq trace selected remaining minimumStart episode
  (CanonicalWorkOpenReady scanned noLater) later =
    canonicalWorkContinueCompleted name key world error value nameEq keyEq trace selected remaining minimumStart
      (canonicalWorkCompleteBlock name key world error value nameEq keyEq selected trace episode scanned noLater) later
canonicalWorkContinueInspection name key world error value nameEq keyEq trace selected remaining minimumStart episode
  (CanonicalWorkOpenInterleaved scanned laterRemains) later =
    CanonicalWorklistNeedsGrouping episode scanned laterRemains

||| The pending-name argument decreases structurally at every accepted block;
||| each episode's body scan decreases structurally too. No arbitrary fuel or
||| identity-as-complete-sort branch hides a failed grouping/order test.
0 canonicalWorkInspectNames :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (pending : List name) ->
  ((selected : name) -> Elem selected pending -> LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  (minimumStart : Nat) -> CanonicalWorklistInspection name key world error value nameEq keyEq trace pending minimumStart
canonicalWorkInspectNames name key world error value nameEq keyEq trace [] episodes minimumStart = CanonicalWorklistEnd
canonicalWorkInspectNames name key world error value nameEq keyEq trace (selected :: remaining) episodes minimumStart =
  canonicalWorkContinueInspection name key world error value nameEq keyEq trace selected remaining minimumStart
    (episodes selected Here)
    (canonicalWorkInspectOpenEpisode name key world error value nameEq keyEq selected trace (episodes selected Here))
    (\nextMinimum => canonicalWorkInspectNames name key world error value nameEq keyEq trace remaining
      (\actor, present => episodes actor (There present)) nextMinimum)

||| Transport the new premise through the ACTUAL sealed all-action origin of
||| one adjacent result, using authenticated count injectivity, not raw casts.
0 uniqueInsertionsAfterAdjacentResult :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq original prefixTrace left right suffix diamond) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  UniqueRawNameInsertions name key world error value nameEq keyEq (swappedTrace result)
uniqueInsertionsAfterAdjacentResult name key world error value protocol nameEq keyEq original prefixTrace left right suffix diamond result unique =
  MkUniqueRawNameInsertions
    (\actor, leftParent, rightParent, leftComponent, rightComponent, leftBirth, rightBirth =>
      uniqueAdjacentOrdinalInjective (transitionCount prefixTrace)
        (locatedActionOrdinal leftBirth) (locatedActionOrdinal rightBirth)
        (locatedActionOrdinal (replayActionOrigin (operationalOccurrenceCorrespondence (swappedOccurrenceFold result)) leftBirth))
        (locatedActionOrdinal (replayActionOrigin (operationalOccurrenceCorrespondence (swappedOccurrenceFold result)) rightBirth))
        (operationalOrdinalRelation (swappedOccurrenceFold result) leftBirth)
        (operationalOrdinalRelation (swappedOccurrenceFold result) rightBirth)
        (uniqueInsertionPosition unique actor leftParent rightParent leftComponent rightComponent
          (replayActionOrigin (operationalOccurrenceCorrespondence (swappedOccurrenceFold result)) leftBirth)
          (replayActionOrigin (operationalOccurrenceCorrespondence (swappedOccurrenceFold result)) rightBirth)))

||| The whole global premise survives the actual finite operational derivation;
||| a reached worklist never needs a second caller-supplied uniqueness witness.
export
0 uniqueInsertionsAfterFiniteDerivation :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq target
uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq FiniteAdjacentSwapDone unique = unique
uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq
  (FiniteAdjacentSwapStep trace prefixTrace left right suffix orientation diamond result target rest) unique =
    uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq rest
      (uniqueInsertionsAfterAdjacentResult name key world error value protocol nameEq keyEq trace prefixTrace left right suffix diamond result unique)

||| One reached worklist ties the pending-order inspection, actual block ranges,
||| current bundle and finite derivation to the SAME current trace. Inspection
||| may still be blocked; this record is deliberately not SortedClosingFreeTrace.
record CanonicalSortingWorklist
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, originalFinal : SystemState name key value world error}
  (original : Transitions initial originalFinal)
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) where
  constructor MkCanonicalSortingWorklist
  workReachedReplay : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original
  0 workReachedUnique : UniqueRawNameInsertions name key world error value nameEq keyEq (sortingCurrentTrace workReachedReplay)
  0 workReachedShape : ClosingFreeTraceShape name key world error value nameEq keyEq (sortingCurrentTrace workReachedReplay)
  0 workReachedFixedOrder : LinearizesSupport name key world error value nameEq keyEq (sortingCurrentFinal workReachedReplay) (orderedSupportNames ordering)
  0 workReachedInspection : CanonicalWorklistInspection name key world error value nameEq keyEq
    (sortingCurrentTrace workReachedReplay) (orderedSupportNames ordering) Z

0 canonicalWorkFixedCurrentOrder :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  LinearizesSupport name key world error value nameEq keyEq (sortingCurrentFinal current) (orderedSupportNames ordering)
canonicalWorkFixedCurrentOrder name key world error value protocol nameEq keyEq {originalFinal} original premises ordering current =
  canonicalSortingFixedLinearization name key world error value protocol nameEq keyEq originalFinal (sortingCurrentFinal current)
    (replayProtocolRanked premises) (replayProtocolRanked (sortingCurrentPremises current))
    (replaySupportMatchesActive premises) (replaySupportMatchesActive (sortingCurrentPremises current))
    (replayedControls (sortingCurrentEndpoint current)) (orderedSupportNames ordering) (orderedSupportLinearization ordering)

||| The next inspection derives reached uniqueness and the SAME desired order
||| from source capital and the actual finite replay. Only reached closing-free
||| shape remains a separate input for a future operational progress producer.
0 canonicalWorkInspectReached :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  ClosingFreeTraceShape name key world error value nameEq keyEq (sortingCurrentTrace current) ->
  CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering
canonicalWorkInspectReached name key world error value protocol nameEq keyEq original premises ordering unique current shape =
  MkCanonicalSortingWorklist current
    (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq (sortingReplayDerivation current) unique)
    shape (canonicalWorkFixedCurrentOrder name key world error value protocol nameEq keyEq original premises ordering current)
    (canonicalWorkInspectNames name key world error value nameEq keyEq (sortingCurrentTrace current) (orderedSupportNames ordering)
      (\selected, present => supportedOpenEpisode shape selected
        (orderSound (canonicalWorkFixedCurrentOrder name key world error value protocol nameEq keyEq original premises ordering current) selected present)) Z)

||| Build the actual initial block/range/derivation worklist from precisely the
||| REVISED O17 inputs. Identity is only its initial reached trace, never an
||| assertion that a blocked input has already become canonically sorted.
0 canonicalWorkStart :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq trace ->
  ClosingFreeTraceShape name key world error value nameEq keyEq trace ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq finalState) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  CanonicalSortingWorklist name key world error value protocol nameEq keyEq trace ordering
canonicalWorkStart name key world error value nameEq keyEq protocol {initial} {finalState} trace premises shape ordering unique =
  canonicalWorkInspectReached name key world error value protocol nameEq keyEq trace premises ordering unique
    (canonicalSortingReplayStart name key world error value protocol nameEq keyEq initial finalState trace premises) shape

||| Every accepted pair of half-open worklist ranges is position-disjoint.
||| Only scalar counts cross the independently existential block states.
0 canonicalWorkRangePositionsApart :
  (start, size, nextStart, earlierPosition, laterPosition : Nat) ->
  LTE (S earlierPosition) size -> LTE (start + size) nextStart ->
  Not (start + earlierPosition = nextStart + laterPosition)
canonicalWorkRangePositionsApart start size nextStart earlierPosition laterPosition bounded separated same =
  LTImpliesNotGTE
    (canonicalRankLTETransitive
      (replace {p = \position => LTE position (start + size)}
        (sym (plusSuccRightSucc start earlierPosition))
        (plusLteMonotoneLeft start (S earlierPosition) size bounded)) separated)
    (replace {p = LTE nextStart} (sym same) (lteAddRight {m = laterPosition} nextStart))

||| Regression view of the actual single-block producer. R173 external
||| normalization is deliberately GATED on the remaining private value stack;
||| public wrapper visibility alone does not promise external reduction.
||| Nothing means grouping remains; Just is an authenticated (start,size), NOT
||| a complete canonical schedule or an input-placement certificate.
public export
0 canonicalWorkOpenBlockRange :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  Maybe (Nat, Nat)
canonicalWorkOpenBlockRange name key world error value nameEq keyEq selected trace episode =
  case canonicalWorkInspectOpenEpisode name key world error value nameEq keyEq selected trace episode of
    CanonicalWorkOpenReady scanned noLater =>
      Just (workRangeStart (canonicalWorkCompleteBlock name key world error value nameEq keyEq selected trace episode scanned noLater),
        workRangeSize (canonicalWorkCompleteBlock name key world error value nameEq keyEq selected trace episode scanned noLater))
    CanonicalWorkOpenInterleaved scanned laterRemains => Nothing

||| Internal-only structural reduction evidence. This is not the removed C34
||| external whole-block normalization assertion: it inspects one actual
||| checked Begin step and distinguishes its actor from a foreign actor.
0 canonicalWorkInternalSingleStepReduction :
  (key, world, error : Type) -> (value : key -> Type) -> (keyEq : DecEq key) ->
  (before, afterState : SystemState Nat key value world error) ->
  (checked : checkedApplyAction @{the (DecEq Nat) %search} @{keyEq} (LBegin 0) before = Just (LBeginTag, afterState)) ->
  (transitionCount (workActorPrefix (canonicalWorkScanActorPrefix Nat key world error value %search 0 {first = before} {finalState = afterState}
    (MoreTransitions (Fired {before} {afterState} %search keyEq (LBegin 0) LBeginTag checked) NoTransitions))) = 1,
   transitionCount (workActorPrefix (canonicalWorkScanActorPrefix Nat key world error value %search 1 {first = before} {finalState = afterState}
    (MoreTransitions (Fired {before} {afterState} %search keyEq (LBegin 0) LBeginTag checked) NoTransitions))) = 0)
canonicalWorkInternalSingleStepReduction key world error value keyEq before afterState checked = (Refl, Refl)

||| The grouping cursor must skip neither an owned lifecycle action nor a
||| registration yielded by this actor. NoLifecycleBy alone would be too weak.
data CanonicalWorkForeignSpan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  (selected : name) -> Transitions first finalState -> Type where
  CanonicalWorkForeignEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {state : SystemState name key value world error} -> {selected : name} ->
    CanonicalWorkForeignSpan selected (NoTransitions {state})
  CanonicalWorkForeignStep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, middle, finalState : SystemState name key value world error} ->
    {selected : name} -> (step : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    (0 excluded : Not (CanonicalWorkActorStep selected step)) ->
    CanonicalWorkForeignSpan selected rest ->
    CanonicalWorkForeignSpan selected (MoreTransitions step rest)

||| Exact first owned action beyond a foreign span, with all reached state
||| indices and decomposition retained together by the search producer.
record CanonicalWorkNextActor
  (name, key, world, error : Type) (value : key -> Type) (selected : name)
  {first, finalState : SystemState name key value world error}
  (trace : Transitions first finalState) where
  constructor MkCanonicalWorkNextActor
  workNextBefore : SystemState name key value world error
  workNextAfter : SystemState name key value world error
  workBeforeNext : Transitions first workNextBefore
  workNextStep : Transition workNextBefore workNextAfter
  workAfterNext : Transitions workNextAfter finalState
  0 workNextOwned : CanonicalWorkActorStep selected workNextStep
  0 workBeforeNextForeign : CanonicalWorkForeignSpan selected workBeforeNext
  0 workNextDecomposition : appendTransitions workBeforeNext (MoreTransitions workNextStep workAfterNext) = trace

0 canonicalWorkNextActorPrepend :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (step : Transition first middle) -> (rest : Transitions middle finalState) ->
  Not (CanonicalWorkActorStep selected step) ->
  CanonicalWorkNextActor name key world error value selected rest ->
  CanonicalWorkNextActor name key world error value selected (MoreTransitions step rest)
canonicalWorkNextActorPrepend name key world error value selected step rest excluded next =
  MkCanonicalWorkNextActor (workNextBefore next) (workNextAfter next)
    (MoreTransitions step (workBeforeNext next)) (workNextStep next) (workAfterNext next)
    (workNextOwned next)
    (CanonicalWorkForeignStep step (workBeforeNext next) excluded (workBeforeNextForeign next))
    (cong (MoreTransitions step) (workNextDecomposition next))

||| Genuine decreasing selection from the worklist's grouping debt. Stop at
||| the FIRST owned action, including yielded registrations (not merely the
||| next lifecycle step); every skipped action is certified foreign.
0 canonicalWorkFindNextActor :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  Not (NoLifecycleBy selected trace) ->
  CanonicalWorkNextActor name key world error value selected trace
canonicalWorkFindNextActor name key world error value nameEq selected NoTransitions remains =
  void (remains NoLifecycleByEnd)
canonicalWorkFindNextActor name key world error value nameEq selected (MoreTransitions step rest) remains =
  case canonicalWorkClassifyActor name key world error value nameEq selected step of
    Yes owned => MkCanonicalWorkNextActor _ _ NoTransitions step rest owned CanonicalWorkForeignEnd Refl
    No foreign => canonicalWorkNextActorPrepend name key world error value selected step rest foreign
      (canonicalWorkFindNextActor name key world error value nameEq selected rest
        (\noTail => remains (NoLifecycleByStep step rest
          (\lifecycle, same => foreign (CanonicalWorkLifecycle lifecycle same)) noTail)))

||| The stronger foreign-action span entails its lifecycle-only projection.
0 canonicalWorkForeignNoLifecycle :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  CanonicalWorkForeignSpan selected trace -> NoLifecycleBy selected trace
canonicalWorkForeignNoLifecycle name key world error value selected CanonicalWorkForeignEnd = NoLifecycleByEnd
canonicalWorkForeignNoLifecycle name key world error value selected (CanonicalWorkForeignStep step rest excluded tail) =
  NoLifecycleByStep step rest (\lifecycle, same => excluded (CanonicalWorkLifecycle lifecycle same))
    (canonicalWorkForeignNoLifecycle name key world error value selected tail)

||| The actual grouping boundary forces a NONEMPTY foreign prefix before the
||| selected next owned action. This gives a genuine positive distance to move.
0 canonicalWorkNextAfterAlien :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (alien : Transition first middle) -> (rest : Transitions middle finalState) ->
  Not (CanonicalWorkActorStep selected alien) ->
  Not (NoLifecycleBy selected (MoreTransitions alien rest)) ->
  (next : CanonicalWorkNextActor name key world error value selected (MoreTransitions alien rest) **
    LT Z (transitionCount (workBeforeNext next)))
canonicalWorkNextAfterAlien name key world error value nameEq selected alien rest foreign remains =
  (canonicalWorkNextActorPrepend name key world error value selected alien rest foreign
    (canonicalWorkFindNextActor name key world error value nameEq selected rest
      (\noTail => remains (NoLifecycleByStep alien rest
        (\lifecycle, same => foreign (CanonicalWorkLifecycle lifecycle same)) noTail))) **
    LTESucc LTEZero)

||| The last foreign action of a nonempty span, with source split and count
||| correlation created simultaneously rather than recovered across states.
record CanonicalWorkForeignSnoc
  (name, key, world, error : Type) (value : key -> Type) (selected : name)
  {first, finalState : SystemState name key value world error}
  (trace : Transitions first finalState) where
  constructor MkCanonicalWorkForeignSnoc
  workSnocBefore : SystemState name key value world error
  workSnocPrefix : Transitions first workSnocBefore
  workSnocLast : Transition workSnocBefore finalState
  0 workSnocPrefixForeign : CanonicalWorkForeignSpan selected workSnocPrefix
  0 workSnocLastForeign : Not (CanonicalWorkActorStep selected workSnocLast)
  0 workSnocDecomposition : appendTransitions workSnocPrefix (MoreTransitions workSnocLast NoTransitions) = trace
  0 workSnocCount : transitionCount trace = S (transitionCount workSnocPrefix)

||| Decreasing structural producer of the foreign action immediately before a
||| selected next action. It returns the exact last action, not a raw-name guess.
0 canonicalWorkSplitForeignLast :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (head : Transition first middle) -> (rest : Transitions middle finalState) ->
  CanonicalWorkForeignSpan selected (MoreTransitions head rest) ->
  CanonicalWorkForeignSnoc name key world error value selected (MoreTransitions head rest)
canonicalWorkSplitForeignLast name key world error value selected head NoTransitions
  (CanonicalWorkForeignStep _ _ excluded tail) =
    MkCanonicalWorkForeignSnoc _ NoTransitions head CanonicalWorkForeignEnd excluded Refl Refl
canonicalWorkSplitForeignLast name key world error value selected head (MoreTransitions next rest)
  (CanonicalWorkForeignStep _ _ excluded tail) =
    case canonicalWorkSplitForeignLast name key world error value selected next rest tail of
      MkCanonicalWorkForeignSnoc lastBefore earlier last earlierForeign lastForeign decomposition count =>
        MkCanonicalWorkForeignSnoc lastBefore (MoreTransitions head earlier) last
          (CanonicalWorkForeignStep head earlier excluded earlierForeign) lastForeign
          (cong (MoreTransitions head) decomposition) (cong S count)

0 canonicalWorkSnocBeforeNext :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  (next : CanonicalWorkNextActor name key world error value selected trace) ->
  LT Z (transitionCount (workBeforeNext next)) ->
  CanonicalWorkForeignSnoc name key world error value selected (workBeforeNext next)
canonicalWorkSnocBeforeNext name key world error value selected
  (MkCanonicalWorkNextActor _ _ NoTransitions step suffix owned foreign decomposition) positive =
    void (succNotLTEzero positive)
canonicalWorkSnocBeforeNext name key world error value selected
  (MkCanonicalWorkNextActor _ _ (MoreTransitions head rest) step suffix owned foreign decomposition) positive =
    canonicalWorkSplitForeignLast name key world error value selected head rest foreign

||| A produced ADJACENT source pair at the grouping frontier. The left action
||| is foreign, the right action belongs to the selected block, and every state
||| and segment is actual. This is not yet a diamond/applicability certificate.
record CanonicalWorkGroupingPair
  (name, key, world, error : Type) (value : key -> Type) (selected : name)
  {first, finalState : SystemState name key value world error}
  (trace : Transitions first finalState) where
  constructor MkCanonicalWorkGroupingPair
  workPairFirst : SystemState name key value world error
  workPairMiddle : SystemState name key value world error
  workPairFinal : SystemState name key value world error
  workPairPrefix : Transitions first workPairFirst
  workPairLeft : Transition workPairFirst workPairMiddle
  workPairRight : Transition workPairMiddle workPairFinal
  workPairSuffix : Transitions workPairFinal finalState
  0 workPairLeftForeign : Not (CanonicalWorkActorStep selected workPairLeft)
  0 workPairRightOwned : CanonicalWorkActorStep selected workPairRight
  0 workPairDecomposition : appendTransitions workPairPrefix
    (MoreTransitions workPairLeft (MoreTransitions workPairRight workPairSuffix)) = trace

0 canonicalWorkGroupingPairFromSnoc :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  (next : CanonicalWorkNextActor name key world error value selected trace) ->
  CanonicalWorkForeignSnoc name key world error value selected (workBeforeNext next) ->
  CanonicalWorkGroupingPair name key world error value selected trace
canonicalWorkGroupingPairFromSnoc name key world error value selected trace next split =
  MkCanonicalWorkGroupingPair (workSnocBefore split) (workNextBefore next) (workNextAfter next)
    (workSnocPrefix split) (workSnocLast split) (workNextStep next) (workAfterNext next)
    (workSnocLastForeign split) (workNextOwned next)
    (trans (sym (appendTransitionsAssociative (workSnocPrefix split)
      (MoreTransitions (workSnocLast split) NoTransitions) (MoreTransitions (workNextStep next) (workAfterNext next))))
      (trans (cong (\earlier => appendTransitions earlier (MoreTransitions (workNextStep next) (workAfterNext next)))
        (workSnocDecomposition split)) (workNextDecomposition next)))

0 canonicalWorkGroupingPairFromNext :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  (next : CanonicalWorkNextActor name key world error value selected trace) ->
  LT Z (transitionCount (workBeforeNext next)) ->
  CanonicalWorkGroupingPair name key world error value selected trace
canonicalWorkGroupingPairFromNext name key world error value selected trace next positive =
  canonicalWorkGroupingPairFromSnoc name key world error value selected trace next
    (canonicalWorkSnocBeforeNext name key world error value selected next positive)

||| Close the structural selection obligation of an actual grouping stop.
||| No adjacency, selected action, target trace or diamond is supplied.
0 canonicalWorkGroupingFromBoundary :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) -> CanonicalWorkActorBoundary selected trace ->
  Not (NoLifecycleBy selected trace) -> CanonicalWorkGroupingPair name key world error value selected trace
canonicalWorkGroupingFromBoundary name key world error value nameEq selected _ CanonicalWorkBoundaryEnd remains =
  void (remains NoLifecycleByEnd)
canonicalWorkGroupingFromBoundary name key world error value nameEq selected _
  (CanonicalWorkBoundaryBlocked alien rest foreign) remains =
    case canonicalWorkNextAfterAlien name key world error value nameEq selected alien rest foreign remains of
      (next ** positive) => canonicalWorkGroupingPairFromNext name key world error value selected
        (MoreTransitions alien rest) next positive

0 canonicalWorkGroupingPairPrepend :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (earlier : Transitions first middle) -> (rest : Transitions middle finalState) ->
  CanonicalWorkGroupingPair name key world error value selected rest ->
  CanonicalWorkGroupingPair name key world error value selected (appendTransitions earlier rest)
canonicalWorkGroupingPairPrepend name key world error value selected earlier rest pair =
  MkCanonicalWorkGroupingPair (workPairFirst pair) (workPairMiddle pair) (workPairFinal pair)
    (appendTransitions earlier (workPairPrefix pair)) (workPairLeft pair) (workPairRight pair) (workPairSuffix pair)
    (workPairLeftForeign pair) (workPairRightOwned pair)
    (trans (appendTransitionsAssociative earlier (workPairPrefix pair)
      (MoreTransitions (workPairLeft pair) (MoreTransitions (workPairRight pair) (workPairSuffix pair))))
      (cong (appendTransitions earlier) (workPairDecomposition pair)))

||| The blocked open-episode work item itself now PRODUCES a whole-source
||| adjacent foreign/owned pair. Its full prefix is assembled from the exact
||| episode and scan pieces; no existential state equality is guessed.
0 canonicalWorkGroupingPairForEpisode :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
  Not (NoLifecycleBy selected (workActorRest scanned)) ->
  CanonicalWorkGroupingPair name key world error value selected trace
canonicalWorkGroupingPairForEpisode name key world error value nameEq keyEq selected trace episode scanned remains =
  replace {p = CanonicalWorkGroupingPair name key world error value selected}
    (trans (appendTransitionsAssociative (openPrefix episode)
      (MoreTransitions (beginTransition (openBegin episode)) (workActorPrefix scanned)) (workActorRest scanned))
      (trans (cong (\inside => appendTransitions (openPrefix episode) (MoreTransitions (beginTransition (openBegin episode)) inside))
        (workPrefixDecomposition scanned)) (openDecomposition episode)))
    (canonicalWorkGroupingPairPrepend name key world error value selected
      (appendTransitions (openPrefix episode) (MoreTransitions (beginTransition (openBegin episode)) (workActorPrefix scanned)))
      (workActorRest scanned)
      (canonicalWorkGroupingFromBoundary name key world error value nameEq selected (workActorRest scanned) (workPrefixBoundary scanned) remains))

||| The selected grouping cursor retains its membership in the FIXED pending
||| order, so later support/precedence arguments need not reconstruct a name.
record CanonicalWorkSelectedPair
  (name, key, world, error : Type) (value : key -> Type)
  {initial, finalState : SystemState name key value world error}
  (trace : Transitions initial finalState) (pending : List name) where
  constructor MkCanonicalWorkSelectedPair
  workSelectedActor : name
  0 workSelectedPresent : Elem workSelectedActor pending
  workSelectedPair : CanonicalWorkGroupingPair name key world error value workSelectedActor trace

0 canonicalWorkSelectedPairThere :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (head : name) -> (remaining : List name) ->
  Maybe (CanonicalWorkSelectedPair name key world error value trace remaining) ->
  Maybe (CanonicalWorkSelectedPair name key world error value trace (head :: remaining))
canonicalWorkSelectedPairThere name key world error value trace head remaining Nothing = Nothing
canonicalWorkSelectedPairThere name key world error value trace head remaining (Just (MkCanonicalWorkSelectedPair actor present pair)) =
  Just (MkCanonicalWorkSelectedPair actor (There present) pair)

||| Producer over the actual finite worklist. A grouping node yields its real
||| adjacent pair and fixed-order membership. Nothing is NOT sorting success:
||| an ordering-blocked node deliberately remains another progress obligation.
0 canonicalWorkSelectGroupingPair :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (pending : List name) -> (minimumStart : Nat) ->
  CanonicalWorklistInspection name key world error value nameEq keyEq trace pending minimumStart ->
  Maybe (CanonicalWorkSelectedPair name key world error value trace pending)
canonicalWorkSelectGroupingPair name key world error value nameEq keyEq trace _ _ CanonicalWorklistEnd = Nothing
canonicalWorkSelectGroupingPair name key world error value nameEq keyEq trace _ _
  (CanonicalWorklistReady {selected = actor} {remaining} completed startsAfter tail) =
    canonicalWorkSelectedPairThere name key world error value trace actor remaining
      (canonicalWorkSelectGroupingPair name key world error value nameEq keyEq trace remaining
        (workRangeStart completed + workRangeSize completed) tail)
canonicalWorkSelectGroupingPair name key world error value nameEq keyEq trace _ _
  (CanonicalWorklistNeedsGrouping {selected = actor} episode scanned remains) =
    Just (MkCanonicalWorkSelectedPair actor Here
      (canonicalWorkGroupingPairForEpisode name key world error value nameEq keyEq actor trace episode scanned remains))
canonicalWorkSelectGroupingPair name key world error value nameEq keyEq trace _ _
  (CanonicalWorklistNeedsOrdering completed startsTooEarly) = Nothing

0 canonicalWorkChildInsertParentInjective :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (firstChild, secondChild, firstParent, secondParent : name) ->
  (firstComponent, secondComponent : Component key value world error) ->
  (OInsert firstChild (ChildOf firstParent) firstComponent = OInsert secondChild (ChildOf secondParent) secondComponent) ->
  firstParent = secondParent
canonicalWorkChildInsertParentInjective _ _ _ _ _ _ _ _ _ _ _ Refl = Refl

||| In the actual A/O grouping orientation, the previously missing parent
||| exclusion is DERIVED from the foreign/owned split, not a new swap premise.
0 canonicalWorkGroupingParentSafe :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (pair : CanonicalWorkGroupingPair name key world error value selected trace) ->
  PaperActivationStep (workPairLeft pair) ->
  (child, parent : name) -> (component : Component key value world error) ->
  transitionAction (workPairRight pair) = OInsert child (ChildOf parent) component ->
  Not (transitionActor (workPairLeft pair) = parent)
canonicalWorkGroupingParentSafe name key world error value selected pair activation child parent component inserted same =
  case workPairRightOwned pair of
    CanonicalWorkLifecycle lifecycle ownedActor => canonicalFalseNotTrue
      (trans (sym (cong isLifecycleAction inserted)) lifecycle)
    CanonicalWorkRegistration {child = ownChild} {component = ownComponent} actual => workPairLeftForeign pair
      (CanonicalWorkLifecycle (canonicalPaperActivationLifecycle name key world error value (workPairLeft pair) activation)
        (trans same (sym (canonicalWorkChildInsertParentInjective name key world error value
          ownChild child selected parent ownComponent component (trans (sym actual) inserted)))))

||| Actual installation evolution plus a checked paper activation forces an
||| installed output. In the preserved-false branch, LAdvance's installed input
||| is contradictory; no private production endpoint helper is re-exported.
0 canonicalWorkActivationEvolutionInstalled :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (first, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action first = Just (tag, afterState)) ->
  InstallationEvolution name key world error value nameEq keyEq (actionOwner action) first afterState action tag ->
  PaperActivationStep (Fired {before = first} {afterState} nameEq keyEq action tag checked) ->
  installedAt @{nameEq} (actionOwner action) afterState = True
canonicalWorkActivationEvolutionInstalled name key world error value nameEq keyEq first afterState action tag checked
  (RemainedInstalled beforeInstalled afterInstalled) activation = afterInstalled
canonicalWorkActivationEvolutionInstalled name key world error value nameEq keyEq first afterState action tag checked
  (RemainedUninstalled beforeUninstalled afterUninstalled) activation =
    case activation of
      PaperBeginStep {actor} sameAction sameTag => case sameAction of
        Refl => snd (snd (lBeginBoundary nameEq keyEq actor first afterState tag checked))
      PaperIterStep {actor} sameAction sameTag => case sameAction of
        Refl => void (canonicalFalseNotTrue (trans (sym beforeUninstalled)
          (lAdvanceStartsInstalled nameEq keyEq actor first afterState tag
            (checkedActionProjects nameEq keyEq (LAdvance actor) first afterState tag checked))))
      PaperFinishStep {actor} sameAction sameTag => case sameAction of
        Refl => void (canonicalFalseNotTrue (trans (sym beforeUninstalled)
          (lAdvanceStartsInstalled nameEq keyEq actor first afterState tag
            (checkedActionProjects nameEq keyEq (LAdvance actor) first afterState tag checked))))
canonicalWorkActivationEvolutionInstalled name key world error value nameEq keyEq first afterState (LBegin actor) LBeginTag checked
  OpenedInstallation activation = snd (snd (lBeginBoundary nameEq keyEq actor first afterState LBeginTag checked))
canonicalWorkActivationEvolutionInstalled name key world error value nameEq keyEq first afterState (LUnload actor) LUnloadTag checked
  ClosedInstallation (PaperBeginStep Refl sameTag) impossible
canonicalWorkActivationEvolutionInstalled name key world error value nameEq keyEq first afterState (LUnload actor) LUnloadTag checked
  ClosedInstallation (PaperIterStep Refl sameTag) impossible
canonicalWorkActivationEvolutionInstalled name key world error value nameEq keyEq first afterState (LUnload actor) LUnloadTag checked
  ClosedInstallation (PaperFinishStep Refl sameTag) impossible

0 canonicalWorkActivationEndsInstalled :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, afterState : SystemState name key value world error} ->
  (step : Transition first afterState) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step NoTransitions) ->
  PaperActivationStep step -> installedAt @{nameEq} (transitionActor step) afterState = True
canonicalWorkActivationEndsInstalled name key world error value nameEq keyEq {first} {afterState} _
  (AlignedStep action tag checked _ AlignedEnd) activation =
    replace {p = \actor => installedAt @{nameEq} actor afterState = True}
      (sym (canonicalTransitionActorActionOwner (Fired {before = first} {afterState} nameEq keyEq action tag checked)))
      (canonicalWorkActivationEvolutionInstalled name key world error value nameEq keyEq first afterState action tag checked
        (installationEvolutionStep nameEq keyEq (actionOwner action) action tag first afterState checked) activation)

||| The insertion constructor owns its raw scalar; no installedAt goal has to
||| reduce an actionOwner projection to discover it.
0 canonicalWorkInsertOwnerExact :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (child : name) -> (parent : Parent name) ->
  (component : Component key value world error) ->
  (actionOwner {name = name} {key = key} {value = value}
    {world = world} {error = error} (OInsert child parent component) = child)
canonicalWorkInsertOwnerExact name key world error value child parent component = Refl

||| Fired owns the actor equation independently of any installation predicate.
0 canonicalWorkFiredInsertActorExact :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (first, afterState : SystemState name key value world error) ->
  (child : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> (tag : RuleTag) ->
  (checked : (checkedApplyAction @{nameEq} @{keyEq} (OInsert child parent component) first = Just (tag, afterState))) ->
  (transitionActor (Fired {before = first} {afterState = afterState}
    nameEq keyEq (OInsert child parent component) tag checked) = child)
canonicalWorkFiredInsertActorExact name key world error value nameEq keyEq first afterState child parent component tag checked =
  trans (canonicalTransitionActorActionOwner
    (Fired {before = first} {afterState = afterState} nameEq keyEq (OInsert child parent component) tag checked))
    (canonicalWorkInsertOwnerExact name key world error value child parent component)

||| Observed-value cure: the installation goal is indexed by an explicit scalar,
||| with its authenticated transition projection kept as an erased equation.
0 canonicalWorkObservedActivationInstalled :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, afterState : SystemState name key value world error} ->
  (step : Transition first afterState) ->
  (AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step NoTransitions)) ->
  (PaperActivationStep step) -> (observed : name) ->
  (0 exact : (transitionActor step = observed)) ->
  (installedAt {name = name} {key = key} {value = value}
    {world = world} {error = error} @{nameEq} observed afterState = True)
canonicalWorkObservedActivationInstalled name key world error value nameEq keyEq {afterState} step aligned activation observed exact =
  replace {p = \actor => installedAt {name = name} {key = key} {value = value}
    {world = world} {error = error} @{nameEq} actor afterState = True} exact
    (canonicalWorkActivationEndsInstalled name key world error value nameEq keyEq step aligned activation)

||| Actual checked insertion is absent, hence uninstalled, at its source.
||| The producer uses the public lookup observation theorem, not a second case tree.
0 canonicalWorkCheckedInsertUninstalled :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (first, afterState : SystemState name key value world error) ->
  (child : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction @{nameEq} @{keyEq} (OInsert child parent component) first = Just (tag, afterState)) ->
  (installedAt {name = name} {key = key} {value = value}
    {world = world} {error = error} @{nameEq} child first = False)
canonicalWorkCheckedInsertUninstalled name key world error value nameEq keyEq first afterState child parent component tag checked =
  installedAtMissing {name = name} {key = key} {value = value} {world = world} {error = error}
    nameEq child first Nothing
    (successfulInsertAbsent {name = name} {key = key} {value = value} {world = world} {error = error}
      nameEq keyEq child parent component first afterState tag
      (checkedActionProjects nameEq keyEq (OInsert child parent component) first afterState tag checked)) Refl

||| Scalar contradiction only: no Fired/actionOwner expression appears under lookup.
0 canonicalWorkInstalledScalarsDistinct :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (state : SystemState name key value world error) ->
  (active, absent : name) ->
  (installedAt {name = name} {key = key} {value = value}
    {world = world} {error = error} @{nameEq} active state = True) ->
  (installedAt {name = name} {key = key} {value = value}
    {world = world} {error = error} @{nameEq} absent state = False) ->
  (Not (active = absent))
canonicalWorkInstalledScalarsDistinct name key world error value nameEq state active absent installed missing same =
  canonicalFalseNotTrue (trans (sym missing)
    (replace {p = \actor => installedAt {name = name} {key = key} {value = value}
      {world = world} {error = error} @{nameEq} actor state = True} same installed))

||| C58 cure assembled at an OBSERVED actor, with a producer-owned equation.
||| This is not the archived projection-indexed C58 statement: the right side
||| is the actual checked OInsert constructor and the goal compares raw values.
0 canonicalWorkObservedActivationInsertDistinct :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, middle : SystemState name key value world error} ->
  (left : Transition first middle) ->
  (AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left NoTransitions)) ->
  (PaperActivationStep left) -> (observed : name) ->
  (0 exact : (transitionActor left = observed)) ->
  (finalState : SystemState name key value world error) ->
  (child : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction @{nameEq} @{keyEq} (OInsert child parent component) middle = Just (tag, finalState)) ->
  (Not (observed = child))
canonicalWorkObservedActivationInsertDistinct name key world error value nameEq keyEq {middle}
  left aligned activation observed exact finalState child parent component tag checked =
    canonicalWorkInstalledScalarsDistinct name key world error value nameEq middle observed child
      (canonicalWorkObservedActivationInstalled name key world error value nameEq keyEq left aligned activation observed exact)
      (canonicalWorkCheckedInsertUninstalled name key world error value nameEq keyEq middle finalState child parent component tag checked)

||| Authenticate the right constructor from the SAME aligned pair, retaining
||| the explicit left actor observation through the scalar-only cure.
0 canonicalWorkObservedPairInsertDistinct :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle finalState) ->
  (AlignedTransitions name key world error value nameEq keyEq
    (MoreTransitions left (MoreTransitions right NoTransitions))) ->
  (PaperActivationStep left) -> (observed : name) ->
  (0 exact : (transitionActor left = observed)) ->
  (child : name) -> (parent : Parent name) ->
  (component : Component key value world error) ->
  (transitionAction right = OInsert child parent component) ->
  (Not (observed = child))
canonicalWorkObservedPairInsertDistinct name key world error value nameEq keyEq {first} {middle} {finalState} _ _
  (AlignedStep leftAction leftTag leftChecked _ (AlignedStep rightAction rightTag rightChecked _ AlignedEnd))
  activation observed exact child parent component inserted =
    canonicalWorkObservedActivationInsertDistinct name key world error value nameEq keyEq
      (Fired {before = first} {afterState = middle} nameEq keyEq leftAction leftTag leftChecked)
      (AlignedStep leftAction leftTag leftChecked NoTransitions AlignedEnd) activation observed exact
      finalState child parent component rightTag
      (replace {p = \action => checkedApplyAction @{nameEq} @{keyEq} action middle = Just (rightTag, finalState)}
        inserted rightChecked)

||| A root insertion really hoists across a checked activation, with actor
||| distinctness DERIVED from that pair rather than supplied by the sorter.
0 canonicalRootInsertionHoistActual :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (earlier : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right suffix)) = original) ->
  (ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (root : name) -> (component : Component key value world error) ->
  (PaperActivationStep left) -> (transitionAction right = OInsert root Root component) ->
  (CanonicalRootInsertionHoist name key world error value protocol nameEq keyEq original earlier left right suffix root component)
canonicalRootInsertionHoistActual name key world error value protocol nameEq keyEq original earlier left right suffix
  decomposition premises root component activation inserted =
    canonicalRootInsertionHoist name key world error value protocol nameEq keyEq original earlier left right suffix
      decomposition premises root component activation inserted
      (canonicalWorkObservedPairInsertDistinct name key world error value nameEq keyEq left right
        (canonicalSortingPairAligned name key world error value protocol nameEq keyEq original earlier left right suffix decomposition premises)
        activation (transitionActor left) Refl root Root component inserted)

||| Surface-independent occurrence capital: the actual last transition in a
||| snoc prefix, without comparing dependent transition proof terms.
0 canonicalWorkSnocOccurrence :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {initial, before, afterState : SystemState name key value world error} ->
  (earlier : Transitions initial before) -> (step : Transition before afterState) ->
  OccursIn step (appendTransitions earlier (MoreTransitions step NoTransitions))
canonicalWorkSnocOccurrence name key world error value NoTransitions step = OccursHere
canonicalWorkSnocOccurrence name key world error value (MoreTransitions head tail) step =
  OccursLater (canonicalWorkSnocOccurrence name key world error value tail step)

||| An actual checked unload in a prefix ending uninstalled would supply a
||| genuine close. This uses the source's no-closing evidence, never root order.
0 canonicalWorkNoClosingRejectsUnloadPrefix :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, before, afterState, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) -> (earlier : Transitions initial before) ->
  (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LUnload selected) before = Just (tag, afterState)) ->
  (later : Transitions afterState finalState) ->
  (appendTransitions (appendTransitions earlier
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LUnload selected) tag checked) NoTransitions)) later = global) ->
  AlignedTransitions name key world error value nameEq keyEq global ->
  bindings (registry initial) = [] ->
  NoClosingEpisodes name key world error value nameEq keyEq global -> Void
canonicalWorkNoClosingRejectsUnloadPrefix name key world error value nameEq keyEq selected
  {before} {afterState} global earlier tag checked later decomposition aligned initialEmpty noClosing =
    canonicalLifecycleAbsentBeforeUninstalled nameEq keyEq selected
      (appendTransitions earlier
        (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LUnload selected) tag checked) NoTransitions))
      later global decomposition
      (fst (alignedAppendSplit
        (appendTransitions earlier
          (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LUnload selected) tag checked) NoTransitions)) later
        (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym decomposition) aligned))) initialEmpty
      (snd (snd (lUnloadBoundary nameEq keyEq selected before afterState tag
        (checkedActionProjects nameEq keyEq (LUnload selected) before afterState tag checked))))
      noClosing (LUnload selected) tag checked Refl Refl
      (canonicalWorkSnocOccurrence name key world error value earlier
        (Fired {before} {afterState} nameEq keyEq (LUnload selected) tag checked))

||| Consume the exact aligned occurrence returned by an operational origin map.
||| The dictionary and checked equation come from that same source occurrence.
0 canonicalWorkNoClosingRejectsLocatedUnload :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq global ->
  bindings (registry initial) = [] ->
  NoClosingEpisodes name key world error value nameEq keyEq global ->
  LocatedActionOccurrence (LUnload selected) global -> Void
canonicalWorkNoClosingRejectsLocatedUnload name key world error value nameEq keyEq selected
  global aligned initialEmpty noClosing
  (MkLocatedActionOccurrence before afterState earlier step later actionExact decomposition) =
    case snd (alignedAppendSplit earlier (MoreTransitions step later)
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym decomposition) aligned)) of
      AlignedStep action tag checked rest tailAligned => case actionExact of
        Refl => canonicalWorkNoClosingRejectsUnloadPrefix name key world error value nameEq keyEq selected
          global earlier tag checked rest
          (trans (appendTransitionsAssociative earlier
            (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LUnload selected) tag checked) NoTransitions) rest)
            decomposition) aligned initialEmpty noClosing

||| Every genuine closed episode supplies an exact located unload action.
||| Only associativity moves its stored prefix; no proof-irrelevance is used.
0 canonicalWorkClosedUnloadLocation :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  LocatedClosedEpisode name key world error value nameEq keyEq selected global ->
  LocatedActionOccurrence (LUnload selected) global
canonicalWorkClosedUnloadLocation name key world error value nameEq keyEq selected global
  (MkLocatedClosedEpisode pre afterState earlier
    (MkClosedEpisode start last opening inside installed closing) later decomposition) =
      MkLocatedActionOccurrence last afterState
        (appendTransitions earlier (MoreTransitions (beginTransition opening) inside))
        (unloadTransition closing) later Refl
        (trans (appendTransitionsAssociative earlier
          (MoreTransitions (beginTransition opening) inside)
          (MoreTransitions (unloadTransition closing) later))
          (trans (cong (\tail => appendTransitions earlier
            (MoreTransitions (beginTransition opening) tail))
            (sym (appendTransitionsAssociative inside
              (MoreTransitions (unloadTransition closing) NoTransitions) later))) decomposition))

||| No closing episode can appear after an ACTUAL finite adjacent derivation:
||| its unload would have an authenticated source occurrence. This theorem is
||| independent of root placement and does not assume target no-closing.
0 canonicalWorkNoClosingAfterDerivation :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (target : Transitions initial targetFinal) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  bindings (registry initial) = [] ->
  NoClosingEpisodes name key world error value nameEq keyEq source ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target ->
  NoClosingEpisodes name key world error value nameEq keyEq target
canonicalWorkNoClosingAfterDerivation name key world error value nameEq keyEq protocol
  source target aligned initialEmpty noClosing derivation selected episode =
    canonicalWorkNoClosingRejectsLocatedUnload name key world error value nameEq keyEq selected
      source aligned initialEmpty noClosing
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence derivation)
        (canonicalWorkClosedUnloadLocation name key world error value nameEq keyEq selected target episode))

||| Reconstruct reached closing-free shape from its actual replay bundle and
||| source no-closing evidence. The caller supplies no reached shape or target
||| no-closing assertion; both are derived through the sealed operational fold.
0 canonicalWorkReachedShape :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  NoClosingEpisodes name key world error value nameEq keyEq original ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  ClosingFreeTraceShape name key world error value nameEq keyEq (sortingCurrentTrace current)
canonicalWorkReachedShape name key world error value nameEq keyEq protocol original premises noClosing current =
  closingFreeTraceShapeSpike nameEq keyEq protocol (sortingCurrentTrace current)
    (canonicalWorkNoClosingAfterDerivation name key world error value nameEq keyEq protocol
      original (sortingCurrentTrace current) (replayAligned premises) (replayInitialEmpty premises)
      noClosing (sortingReplayDerivation current)) (sortingCurrentPremises current)

||| Scalar initial observation of a producer-owned installed interval.
0 canonicalWorkInstalledTraceStart :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  InstalledTrace name key world error value nameEq keyEq selected trace ->
  installedAt @{nameEq} selected first = True
canonicalWorkInstalledTraceStart name key world error value nameEq keyEq selected _ (InstalledEnd installed) = installed
canonicalWorkInstalledTraceStart name key world error value nameEq keyEq selected _
  (InstalledStep action tag checked rest installed tail) = installed

||| A structural no-lifecycle interval cannot contain this actor's unload.
0 canonicalWorkNoLifecycleRejectsUnload :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) -> NoLifecycleBy selected trace ->
  ActionOccurs (LUnload selected) trace -> Void
canonicalWorkNoLifecycleRejectsUnload name key world error value selected _ NoLifecycleByEnd occurs =
  case occurs of ActionOccursHere step rest same impossible; ActionOccursLater step rest later impossible
canonicalWorkNoLifecycleRejectsUnload name key world error value selected _
  (NoLifecycleByStep step rest excluded tail) (ActionOccursHere _ _ action) =
    excluded (rewrite action in Refl)
      (trans (canonicalTransitionActorActionOwner step) (cong actionOwner action))
canonicalWorkNoLifecycleRejectsUnload name key world error value selected _
  (NoLifecycleByStep step rest excluded tail) (ActionOccursLater _ _ later) =
    canonicalWorkNoLifecycleRejectsUnload name key world error value selected rest tail later

||| An unload cannot occur in an interval installed at every boundary.
||| The checked rule and tail's initial observation refer to the SAME state.
0 canonicalWorkInstalledRejectsUnload :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  InstalledTrace name key world error value nameEq keyEq selected trace ->
  ActionOccurs (LUnload selected) trace -> Void
canonicalWorkInstalledRejectsUnload name key world error value nameEq keyEq selected _ (InstalledEnd installed) occurs =
  case occurs of ActionOccursHere step rest same impossible; ActionOccursLater step rest later impossible
canonicalWorkInstalledRejectsUnload name key world error value nameEq keyEq selected _
  (InstalledStep {first = before} {middle = afterState} action tag checked rest installed tail)
  (ActionOccursHere _ _ same) = case same of
    Refl => canonicalFalseNotTrue
      (trans (sym (snd (snd (lUnloadBoundary nameEq keyEq selected before afterState tag
        (checkedActionProjects nameEq keyEq (LUnload selected) before afterState tag checked)))))
        (canonicalWorkInstalledTraceStart name key world error value nameEq keyEq selected rest tail))
canonicalWorkInstalledRejectsUnload name key world error value nameEq keyEq selected _
  (InstalledStep action tag checked rest installed tail) (ActionOccursLater _ _ later) =
    canonicalWorkInstalledRejectsUnload name key world error value nameEq keyEq selected rest tail later

||| Structurally localize an action occurrence to one actual appended segment.
0 canonicalWorkActionOccursAppendSplit :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (action : Action name key value world error) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (left : Transitions first middle) -> (right : Transitions middle finalState) ->
  ActionOccurs action (appendTransitions left right) ->
  Either (ActionOccurs action left) (ActionOccurs action right)
canonicalWorkActionOccursAppendSplit name key world error value action NoTransitions right occurs = Right occurs
canonicalWorkActionOccursAppendSplit name key world error value action (MoreTransitions head tail) right
  (ActionOccursHere _ _ same) = Left (ActionOccursHere head tail same)
canonicalWorkActionOccursAppendSplit name key world error value action (MoreTransitions head tail) right
  (ActionOccursLater _ _ later) =
    case canonicalWorkActionOccursAppendSplit name key world error value action tail right later of
      Left before => Left (ActionOccursLater head tail before)
      Right after => Right after

||| Embed a real suffix action occurrence under its actual earlier prefix.
0 canonicalWorkActionOccursUnderPrefix :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (action : Action name key value world error) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (earlier : Transitions first middle) -> (later : Transitions middle finalState) ->
  ActionOccurs action later -> ActionOccurs action (appendTransitions earlier later)
canonicalWorkActionOccursUnderPrefix name key world error value action NoTransitions later occurs = occurs
canonicalWorkActionOccursUnderPrefix name key world error value action (MoreTransitions head tail) later occurs =
  ActionOccursLater head (appendTransitions tail later)
    (canonicalWorkActionOccursUnderPrefix name key world error value action tail later occurs)

||| A genuine open episode excludes unloads over the WHOLE trace: none before
||| its first lifecycle action, its opening is Begin, and its suffix is installed.
0 canonicalWorkOpenEpisodeRejectsUnload :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected global ->
  ActionOccurs (LUnload selected) global -> Void
canonicalWorkOpenEpisodeRejectsUnload name key world error value nameEq keyEq selected global
  (MkLocatedInterleavedOpenEpisode pre start earlier opening inside installed noEarlier active decomposition) occurs =
    case canonicalWorkActionOccursAppendSplit name key world error value (LUnload selected)
      earlier (MoreTransitions (beginTransition opening) inside)
      (replace {p = ActionOccurs (LUnload selected)} (sym decomposition) occurs) of
        Left before => canonicalWorkNoLifecycleRejectsUnload name key world error value selected earlier noEarlier before
        Right (ActionOccursHere _ _ same) => case same of Refl impossible
        Right (ActionOccursLater _ _ later) =>
          canonicalWorkInstalledRejectsUnload name key world error value nameEq keyEq selected inside installed later

||| Consume an explicit observed support Bool and its producer-owned equation.
||| Both shape branches rule out the same actual unload occurrence.
0 canonicalWorkShapeRejectsUnloadObserved :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  ClosingFreeTraceShape name key world error value nameEq keyEq global ->
  (selected : name) -> (observed : Bool) ->
  (isSupported @{nameEq} @{keyEq} selected finalState = observed) ->
  ActionOccurs (LUnload selected) global -> Void
canonicalWorkShapeRejectsUnloadObserved name key world error value nameEq keyEq global shape selected True exact occurs =
  canonicalWorkOpenEpisodeRejectsUnload name key world error value nameEq keyEq selected global
    (supportedOpenEpisode shape selected exact) occurs
canonicalWorkShapeRejectsUnloadObserved name key world error value nameEq keyEq global shape selected False exact occurs =
  canonicalWorkNoLifecycleRejectsUnload name key world error value selected global
    (unsupportedTakesNoLifecycle shape selected exact) occurs

||| The EXISTING O17 shape input already implies genuine no-closing; no new
||| source hypothesis or specialized choice of the O13 producer is required.
0 canonicalWorkShapeNoClosing :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  ClosingFreeTraceShape name key world error value nameEq keyEq global ->
  NoClosingEpisodes name key world error value nameEq keyEq global
canonicalWorkShapeNoClosing name key world error value nameEq keyEq {finalState} global shape selected episode =
  case canonicalWorkClosedUnloadLocation name key world error value nameEq keyEq selected global episode of
    MkLocatedActionOccurrence before afterState earlier step later action decomposition =>
      canonicalWorkShapeRejectsUnloadObserved name key world error value nameEq keyEq global shape selected
        (isSupported @{nameEq} @{keyEq} selected finalState) Refl
        (replace {p = ActionOccurs (LUnload selected)} decomposition
          (canonicalWorkActionOccursUnderPrefix name key world error value (LUnload selected)
            earlier (MoreTransitions step later) (ActionOccursHere step later action)))

||| Full reached-shape preservation from exactly the existing O17 source
||| shape/bundle, with no new no-closing premise and no root-placement claim.
0 canonicalWorkReachedShapeFromInput :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  ClosingFreeTraceShape name key world error value nameEq keyEq original ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  ClosingFreeTraceShape name key world error value nameEq keyEq (sortingCurrentTrace current)
canonicalWorkReachedShapeFromInput name key world error value nameEq keyEq protocol original premises shape current =
  canonicalWorkReachedShape name key world error value nameEq keyEq protocol original premises
    (canonicalWorkShapeNoClosing name key world error value nameEq keyEq original shape) current

||| Reinspect all block ranges/order at the same ACTUAL reached trace after
||| deriving its shape. A blocked worklist remains blocked, not falsely sorted.
0 canonicalWorkInspectReachedDerived :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  ClosingFreeTraceShape name key world error value nameEq keyEq original ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering
canonicalWorkInspectReachedDerived name key world error value nameEq keyEq protocol
  original premises shape ordering unique current =
    canonicalWorkInspectReached name key world error value protocol nameEq keyEq original premises ordering unique current
      (canonicalWorkReachedShapeFromInput name key world error value nameEq keyEq protocol original premises shape current)

||| Accept one genuinely sealed adjacent result and rebuild the reached
||| bundle/derivation/uniqueness/shape/order/range inspection together. This
||| neither chooses a swap nor asserts that the reinspection is already ready.
0 canonicalWorkAcceptAdjacentResult :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq original ->
  ClosingFreeTraceShape name key world error value nameEq keyEq original ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (current : CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering) ->
  {pairFirst, pairMiddle, pairFinal : SystemState name key value world error} ->
  (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal (sortingCurrentFinal (workReachedReplay current))) ->
  AdjacentSwapOrientationEvidence left right ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  AdjacentSwapResult name key world error value protocol nameEq keyEq
    (sortingCurrentTrace (workReachedReplay current)) prefixTrace left right suffix diamond ->
  CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering
canonicalWorkAcceptAdjacentResult name key world error value nameEq keyEq protocol
  original premises shape ordering unique current prefixTrace left right suffix orientation diamond result =
    canonicalWorkInspectReachedDerived name key world error value nameEq keyEq protocol
      original premises shape ordering unique
      (canonicalSortingReplayExtend name key world error value protocol nameEq keyEq original
        (workReachedReplay current) prefixTrace left right suffix orientation diamond result)

||| Total positive rule classifier for the actual action/tag pair. Nothing is
||| deliberately NOT a proof of inapplicability or of absence from O17 inputs.
0 canonicalWorkInspectPaperStep :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) ->
  Maybe (Either (PaperActivationStep step) (PaperOrchestrationStep step))
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (OInsert actor parent component) tag checked) = Just (Right (PaperInsertStep Refl))
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (ORetire actor) tag checked) = Just (Right (PaperRetireStep Refl))
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (ORemove actor) tag checked) = Just (Right (PaperRemoveStep Refl))
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (LBegin actor) LBeginTag checked) = Just (Left (PaperBeginStep Refl Refl))
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (LBegin actor) tag checked) = Nothing
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (LAdvance actor) LIterTag checked) = Just (Left (PaperIterStep Refl Refl))
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (LAdvance actor) LFinishTag checked) = Just (Left (PaperFinishStep Refl Refl))
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (LAdvance actor) tag checked) = Nothing
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (LDivert actor) tag checked) = Nothing
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (LLeave actor) tag checked) = Nothing
canonicalWorkInspectPaperStep name key world error value
  (Fired stepNameEq stepKeyEq (LUnload actor) tag checked) = Nothing

||| Inspect both ACTUAL adjacent transitions and construct the matching one of
||| four orientation witnesses. No diamond or early applicability is asserted.
export
0 canonicalWorkInspectOrientation :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle finalState) ->
  Maybe (AdjacentSwapOrientationEvidence left right)
canonicalWorkInspectOrientation name key world error value left right =
  case (canonicalWorkInspectPaperStep name key world error value left,
        canonicalWorkInspectPaperStep name key world error value right) of
    (Just (Left leftActivation), Just (Left rightActivation)) =>
      Just (AdjacentActivationActivation left right leftActivation rightActivation)
    (Just (Left leftActivation), Just (Right rightOrchestration)) =>
      Just (AdjacentActivationOrchestration left right leftActivation rightOrchestration)
    (Just (Right leftOrchestration), Just (Left rightActivation)) =>
      Just (AdjacentOrchestrationActivation left right leftOrchestration rightActivation)
    (Just (Right leftOrchestration), Just (Right rightOrchestration)) =>
      Just (AdjacentOrchestrationOrchestration left right leftOrchestration rightOrchestration)
    _ => Nothing

||| A paper activation owned by the selected block has that exact actor.
||| The registration alternative is excluded using only scalar action class.
0 canonicalWorkOwnedActivationActor :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> CanonicalWorkActorStep selected step ->
  PaperActivationStep step -> transitionActor step = selected
canonicalWorkOwnedActivationActor name key world error value selected step
  (CanonicalWorkLifecycle lifecycle actor) activation = actor
canonicalWorkOwnedActivationActor name key world error value selected step
  (CanonicalWorkRegistration action) activation =
    void (canonicalFalseNotTrue (trans (sym (cong isLifecycleAction action))
      (canonicalPaperActivationLifecycle name key world error value step activation)))

||| A/A grouping actor distinctness comes from the SAME selected pair's
||| foreign/owned evidence; it is not an additional caller-supplied inequality.
0 canonicalWorkGroupingActivationsDistinct :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  (pair : CanonicalWorkGroupingPair name key world error value selected global) ->
  PaperActivationStep (workPairLeft pair) -> PaperActivationStep (workPairRight pair) ->
  Not (transitionActor (workPairLeft pair) = transitionActor (workPairRight pair))
canonicalWorkGroupingActivationsDistinct name key world error value selected global pair leftActivation rightActivation same =
  workPairLeftForeign pair
    (CanonicalWorkLifecycle {name} {key} {world} {error} {value} {selected}
      {step = workPairLeft pair}
      (canonicalPaperActivationLifecycle name key world error value (workPairLeft pair) leftActivation)
      (trans same (canonicalWorkOwnedActivationActor name key world error value selected
        (workPairRight pair) (workPairRightOwned pair) rightActivation)))

||| Scalar length of the exact source prefix through the left adjacent node.
0 canonicalWorkSnocTransitionCount :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {initial, before, afterState : SystemState name key value world error} ->
  (earlier : Transitions initial before) -> (step : Transition before afterState) ->
  transitionCount (appendTransitions earlier (MoreTransitions step NoTransitions)) =
    S (transitionCount earlier)
canonicalWorkSnocTransitionCount name key world error value NoTransitions step = Refl
canonicalWorkSnocTransitionCount name key world error value (MoreTransitions head tail) step =
  cong S (canonicalWorkSnocTransitionCount name key world error value tail step)

||| Locate the ACTUAL right source node from the sealed adjacent result.
||| This is generic occurrence capital, not a root-placement operation.
0 canonicalWorkOriginalRightLocation :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  AdjacentSwapResult name key world error value protocol nameEq keyEq original prefixTrace left right suffix diamond ->
  LocatedActionOccurrence (transitionAction right) original
canonicalWorkOriginalRightLocation name key world error value nameEq keyEq protocol {pairMiddle} {pairFinal}
  original prefixTrace left right suffix diamond result =
    MkLocatedActionOccurrence pairMiddle pairFinal
      (appendTransitions prefixTrace (MoreTransitions left NoTransitions)) right suffix Refl
      (trans (appendTransitionsAssociative prefixTrace (MoreTransitions left NoTransitions)
        (MoreTransitions right suffix)) (originalDecomposition result))

||| Locate that right action at the actual moved node in the returned trace.
||| The label and decomposition come from the same diamond and sealed result.
0 canonicalWorkMovedRightLocation :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq original prefixTrace left right suffix diamond) ->
  LocatedActionOccurrence (transitionAction right) (swappedTrace result)
canonicalWorkMovedRightLocation name key world error value nameEq keyEq protocol {pairFirst}
  original prefixTrace left right suffix diamond result =
    MkLocatedActionOccurrence pairFirst (swappedMiddle diamond) prefixTrace (movedRight diamond)
      (MoreTransitions (movedLeft diamond) (replayedSuffix result)) (movedRightAction diamond)
      (sym (swappedDecomposition result))

||| Genuine LOCAL progress: the selected right node's actual ordinal strictly
||| decreases under this sealed swap. This is NOT a global sorting measure;
||| changes to other positions and the worklist choice remain to be accounted.
0 canonicalWorkRightOrdinalDecreases :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq original prefixTrace left right suffix diamond) ->
  LT (locatedActionOrdinal (canonicalWorkMovedRightLocation name key world error value nameEq keyEq protocol
        original prefixTrace left right suffix diamond result))
     (locatedActionOrdinal (canonicalWorkOriginalRightLocation name key world error value nameEq keyEq protocol
        original prefixTrace left right suffix diamond result))
canonicalWorkRightOrdinalDecreases name key world error value nameEq keyEq protocol
  original prefixTrace left right suffix diamond result =
    replace {p = \ordinal => LT (transitionCount prefixTrace) ordinal}
      (sym (canonicalWorkSnocTransitionCount name key world error value prefixTrace left)) reflexive

||| Preserve installed-at-every-boundary evidence on an actual suffix.
0 canonicalWorkInstalledAppendRight :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (earlier : Transitions first middle) -> (later : Transitions middle finalState) ->
  InstalledTrace name key world error value nameEq keyEq selected (appendTransitions earlier later) ->
  InstalledTrace name key world error value nameEq keyEq selected later
canonicalWorkInstalledAppendRight name key world error value nameEq keyEq selected NoTransitions later installed = installed
canonicalWorkInstalledAppendRight name key world error value nameEq keyEq selected (MoreTransitions _ tail) later
  (InstalledStep action tag checked _ installed tailInstalled) =
    canonicalWorkInstalledAppendRight name key world error value nameEq keyEq selected tail later tailInstalled

||| The ACTUAL scan residual remains inside the selected installed episode.
||| This is derived from its producer-owned decomposition, not a new premise.
0 canonicalWorkScannedResidualInstalled :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected global) ->
  (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
  InstalledTrace name key world error value nameEq keyEq selected (workActorRest scanned)
canonicalWorkScannedResidualInstalled name key world error value nameEq keyEq selected global episode scanned =
  canonicalWorkInstalledAppendRight name key world error value nameEq keyEq selected
    (workActorPrefix scanned) (workActorRest scanned)
    (replace {p = InstalledTrace name key world error value nameEq keyEq selected}
      (sym (workPrefixDecomposition scanned)) (openInstalled episode))

||| Authenticate the actual selected grouping right action in its own trace.
0 canonicalWorkGroupingRightOccurs :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  (pair : CanonicalWorkGroupingPair name key world error value selected global) ->
  ActionOccurs (transitionAction (workPairRight pair)) global
canonicalWorkGroupingRightOccurs name key world error value selected global pair =
  replace {p = ActionOccurs (transitionAction (workPairRight pair))} (workPairDecomposition pair)
    (canonicalWorkActionOccursUnderPrefix name key world error value (transitionAction (workPairRight pair))
      (workPairPrefix pair) (MoreTransitions (workPairLeft pair) (MoreTransitions (workPairRight pair) (workPairSuffix pair)))
      (ActionOccursLater (workPairLeft pair) (MoreTransitions (workPairRight pair) (workPairSuffix pair))
        (ActionOccursHere (workPairRight pair) (workPairSuffix pair) Refl)))

||| Installed intervals cannot contain a new Begin by that actor: its checked
||| rule requires the SAME before-state to be uninstalled.
0 canonicalWorkInstalledRejectsBegin :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  InstalledTrace name key world error value nameEq keyEq selected trace ->
  ActionOccurs (LBegin selected) trace -> Void
canonicalWorkInstalledRejectsBegin name key world error value nameEq keyEq selected _ (InstalledEnd installed) occurs =
  case occurs of ActionOccursHere step rest same impossible; ActionOccursLater step rest later impossible
canonicalWorkInstalledRejectsBegin name key world error value nameEq keyEq selected _
  (InstalledStep {first = before} {middle = afterState} action tag checked rest installed tail)
  (ActionOccursHere _ _ same) = case same of
    Refl => canonicalFalseNotTrue
      (trans (sym (fst (snd (lBeginBoundary nameEq keyEq selected before afterState tag checked)))) installed)
canonicalWorkInstalledRejectsBegin name key world error value nameEq keyEq selected _
  (InstalledStep action tag checked rest installed tail) (ActionOccursLater _ _ later) =
    canonicalWorkInstalledRejectsBegin name key world error value nameEq keyEq selected rest tail later

||| An observed Begin in the selected ownership class names that SAME actor.
||| Registration ownership cannot masquerade as a lifecycle action.
0 canonicalWorkOwnedBeginActor :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> CanonicalWorkActorStep selected step ->
  (observedActor : name) -> transitionAction step = LBegin observedActor -> observedActor = selected
canonicalWorkOwnedBeginActor name key world error value selected step
  (CanonicalWorkLifecycle lifecycle actor) observedActor begins =
    trans (sym (trans (canonicalTransitionActorActionOwner step) (cong actionOwner begins))) actor
canonicalWorkOwnedBeginActor name key world error value selected step
  (CanonicalWorkRegistration inserted) observedActor begins =
    void (canonicalFalseNotTrue (trans (sym (cong isLifecycleAction inserted)) (cong isLifecycleAction begins)))

||| In an installed residual, the owned right node cannot be ANY Begin.
||| Its actor is derived from the same pair before applying the rule boundary.
0 canonicalWorkInstalledPairRejectsBegin :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  (pair : CanonicalWorkGroupingPair name key world error value selected trace) ->
  InstalledTrace name key world error value nameEq keyEq selected trace ->
  (observedActor : name) -> Not (transitionAction (workPairRight pair) = LBegin observedActor)
canonicalWorkInstalledPairRejectsBegin name key world error value nameEq keyEq selected trace pair installed observedActor begins =
  canonicalWorkInstalledRejectsBegin name key world error value nameEq keyEq selected trace installed
    (replace {p = \action => ActionOccurs action trace}
      (trans begins (cong LBegin (canonicalWorkOwnedBeginActor name key world error value selected
        (workPairRight pair) (workPairRightOwned pair) observedActor begins)))
      (canonicalWorkGroupingRightOccurs name key world error value selected trace pair))

||| Reindexing the grouping packet along genuine trace equality preserves its
||| observed right ACTION. No equality of proof-bearing transitions is needed.
0 canonicalWorkReindexPairRightAction :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (source, target : Transitions initial finalState) -> (same : source = target) ->
  (pair : CanonicalWorkGroupingPair name key world error value selected source) ->
  transitionAction (workPairRight (replace {p = CanonicalWorkGroupingPair name key world error value selected} same pair)) =
    transitionAction (workPairRight pair)
canonicalWorkReindexPairRightAction name key world error value selected _ _ Refl pair = Refl

||| The EXISTING whole-episode selection producer returns the same observed
||| right action as its exact installed residual selection. No replacement
||| selector or stronger pair record is introduced.
0 canonicalWorkEpisodePairRightAction :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
  (remains : Not (NoLifecycleBy selected (workActorRest scanned))) ->
  transitionAction (workPairRight (canonicalWorkGroupingPairForEpisode name key world error value
    nameEq keyEq selected trace episode scanned remains)) =
  transitionAction (workPairRight (canonicalWorkGroupingFromBoundary name key world error value
    nameEq selected (workActorRest scanned) (workPrefixBoundary scanned) remains))
canonicalWorkEpisodePairRightAction name key world error value nameEq keyEq selected trace episode scanned remains =
  canonicalWorkReindexPairRightAction name key world error value selected
    (appendTransitions
      (appendTransitions (openPrefix episode) (MoreTransitions (beginTransition (openBegin episode)) (workActorPrefix scanned)))
      (workActorRest scanned)) trace
    (trans (appendTransitionsAssociative (openPrefix episode)
      (MoreTransitions (beginTransition (openBegin episode)) (workActorPrefix scanned)) (workActorRest scanned))
      (trans (cong (\inside => appendTransitions (openPrefix episode) (MoreTransitions (beginTransition (openBegin episode)) inside))
        (workPrefixDecomposition scanned)) (openDecomposition episode)))
    (canonicalWorkGroupingPairPrepend name key world error value selected
      (appendTransitions (openPrefix episode) (MoreTransitions (beginTransition (openBegin episode)) (workActorPrefix scanned)))
      (workActorRest scanned)
      (canonicalWorkGroupingFromBoundary name key world error value nameEq selected
        (workActorRest scanned) (workPrefixBoundary scanned) remains))

||| The SAME existing whole-episode grouping producer cannot select a Begin
||| on the right: its selected node really lies inside the installed body.
||| This closes a needed provenance fact, not early activation applicability.
0 canonicalWorkEpisodePairRejectsBegin :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
  (remains : Not (NoLifecycleBy selected (workActorRest scanned))) ->
  (observedActor : name) ->
  Not (transitionAction (workPairRight (canonicalWorkGroupingPairForEpisode name key world error value
    nameEq keyEq selected trace episode scanned remains)) = LBegin observedActor)
canonicalWorkEpisodePairRejectsBegin name key world error value nameEq keyEq selected trace episode scanned remains observedActor begins =
  canonicalWorkInstalledPairRejectsBegin name key world error value nameEq keyEq selected (workActorRest scanned)
    (canonicalWorkGroupingFromBoundary name key world error value nameEq selected
      (workActorRest scanned) (workPrefixBoundary scanned) remains)
    (canonicalWorkScannedResidualInstalled name key world error value nameEq keyEq selected trace episode scanned)
    observedActor
    (trans (sym (canonicalWorkEpisodePairRightAction name key world error value nameEq keyEq selected
      trace episode scanned remains)) begins)

||| For an ACTUAL selected episode pair, its paper activation alternative is
||| an Iter/Finish continuation, not an initial Begin that merely became enabled
||| by the foreign left action. Early applicability still needs its own proof.
0 canonicalWorkEpisodePairActivationContinuation :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (episode : LocatedInterleavedOpenEpisode name key world error value nameEq keyEq selected trace) ->
  (scanned : CanonicalWorkActorPrefix name key world error value nameEq selected (openInside episode)) ->
  (remains : Not (NoLifecycleBy selected (workActorRest scanned))) ->
  PaperActivationStep (workPairRight (canonicalWorkGroupingPairForEpisode name key world error value
    nameEq keyEq selected trace episode scanned remains)) ->
  (actor : name **
    (transitionAction (workPairRight (canonicalWorkGroupingPairForEpisode name key world error value
      nameEq keyEq selected trace episode scanned remains)) = LAdvance actor,
     Either
      (transitionTag (workPairRight (canonicalWorkGroupingPairForEpisode name key world error value
        nameEq keyEq selected trace episode scanned remains)) = LIterTag)
      (transitionTag (workPairRight (canonicalWorkGroupingPairForEpisode name key world error value
        nameEq keyEq selected trace episode scanned remains)) = LFinishTag)))
canonicalWorkEpisodePairActivationContinuation name key world error value nameEq keyEq selected
  trace episode scanned remains (PaperBeginStep {actor} action tag) =
    void (canonicalWorkEpisodePairRejectsBegin name key world error value nameEq keyEq selected
      trace episode scanned remains actor action)
canonicalWorkEpisodePairActivationContinuation name key world error value nameEq keyEq selected
  trace episode scanned remains (PaperIterStep {actor} action tag) = (actor ** (action, Left tag))
canonicalWorkEpisodePairActivationContinuation name key world error value nameEq keyEq selected
  trace episode scanned remains (PaperFinishStep {actor} action tag) = (actor ** (action, Right tag))

||| Specification of the actual Maybe selection result. Nothing remains only
||| absence of a selected grouping pair; it is NOT successful sorting.
0 canonicalWorkSelectedAvoidsBegin :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (pending : List name) ->
  Maybe (CanonicalWorkSelectedPair name key world error value trace pending) -> Type
canonicalWorkSelectedAvoidsBegin name key world error value trace pending Nothing = ()
canonicalWorkSelectedAvoidsBegin name key world error value trace pending (Just found) =
  (actor : name) -> Not (transitionAction (workPairRight (workSelectedPair found)) = LBegin actor)

||| Pending-order membership lifting preserves the same selected right action.
0 canonicalWorkSelectedThereAvoidsBegin :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (head : name) -> (remaining : List name) ->
  (found : Maybe (CanonicalWorkSelectedPair name key world error value trace remaining)) ->
  canonicalWorkSelectedAvoidsBegin name key world error value trace remaining found ->
  canonicalWorkSelectedAvoidsBegin name key world error value trace (head :: remaining)
    (canonicalWorkSelectedPairThere name key world error value trace head remaining found)
canonicalWorkSelectedThereAvoidsBegin name key world error value trace head remaining Nothing valid = ()
canonicalWorkSelectedThereAvoidsBegin name key world error value trace head remaining
  (Just (MkCanonicalWorkSelectedPair actor present pair)) valid = valid

||| The EXISTING actual worklist selector always preserves its inside-episode
||| provenance: every selected right node excludes Begin, including after any
||| number of ready nodes. No stronger arbitrary-pair hypothesis is assumed.
0 canonicalWorkSelectionAvoidsBegin :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (pending : List name) -> (minimumStart : Nat) ->
  (inspection : CanonicalWorklistInspection name key world error value nameEq keyEq trace pending minimumStart) ->
  canonicalWorkSelectedAvoidsBegin name key world error value trace pending
    (canonicalWorkSelectGroupingPair name key world error value nameEq keyEq trace pending minimumStart inspection)
canonicalWorkSelectionAvoidsBegin name key world error value nameEq keyEq trace _ _ CanonicalWorklistEnd = ()
canonicalWorkSelectionAvoidsBegin name key world error value nameEq keyEq trace _ _
  (CanonicalWorklistReady {selected = actor} {remaining} completed startsAfter tail) =
    canonicalWorkSelectedThereAvoidsBegin name key world error value trace actor remaining
      (canonicalWorkSelectGroupingPair name key world error value nameEq keyEq trace remaining
        (workRangeStart completed + workRangeSize completed) tail)
      (canonicalWorkSelectionAvoidsBegin name key world error value nameEq keyEq trace remaining
        (workRangeStart completed + workRangeSize completed) tail)
canonicalWorkSelectionAvoidsBegin name key world error value nameEq keyEq trace _ _
  (CanonicalWorklistNeedsGrouping {selected = actor} episode scanned remains) =
    canonicalWorkEpisodePairRejectsBegin name key world error value nameEq keyEq actor trace episode scanned remains
canonicalWorkSelectionAvoidsBegin name key world error value nameEq keyEq trace _ _
  (CanonicalWorklistNeedsOrdering completed startsTooEarly) = ()

||| Package the actual optional selection with its proven inside-episode
||| consequence, keeping the observed packet and proof correlated for dispatch.
||| Neither Nothing nor non-Begin alone authorizes a swap.
0 canonicalWorkSelectGroupingWithProvenance :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (pending : List name) -> (minimumStart : Nat) ->
  CanonicalWorklistInspection name key world error value nameEq keyEq trace pending minimumStart ->
  (chosen : Maybe (CanonicalWorkSelectedPair name key world error value trace pending) **
    canonicalWorkSelectedAvoidsBegin name key world error value trace pending chosen)
canonicalWorkSelectGroupingWithProvenance name key world error value nameEq keyEq trace pending minimumStart inspection =
  (canonicalWorkSelectGroupingPair name key world error value nameEq keyEq trace pending minimumStart inspection **
    canonicalWorkSelectionAvoidsBegin name key world error value nameEq keyEq trace pending minimumStart inspection)

||| Ownership plus orchestration class forces a generated insertion under the
||| selected actor. This is a source fact, independent of any root phase.
0 canonicalWorkOwnedOrchestrationInsertion :
  (name, key, world, error : Type) -> (value : key -> Type) -> (selected : name) ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) ->
  (CanonicalWorkActorStep selected step) -> (PaperOrchestrationStep step) ->
  (child : name ** (component : Component key value world error **
    (transitionAction step = OInsert child (ChildOf selected) component)))
canonicalWorkOwnedOrchestrationInsertion name key world error value selected step
  (CanonicalWorkRegistration {child} {component} inserted) orchestration =
    (child ** (component ** inserted))
canonicalWorkOwnedOrchestrationInsertion name key world error value selected step
  (CanonicalWorkLifecycle lifecycle actor) (PaperInsertStep inserted) =
    void (canonicalFalseNotTrue (trans (sym (cong isLifecycleAction inserted)) lifecycle))
canonicalWorkOwnedOrchestrationInsertion name key world error value selected step
  (CanonicalWorkLifecycle lifecycle actor) (PaperRetireStep retired) =
    void (canonicalFalseNotTrue (trans (sym (cong isLifecycleAction retired)) lifecycle))
canonicalWorkOwnedOrchestrationInsertion name key world error value selected step
  (CanonicalWorkLifecycle lifecycle actor) (PaperRemoveStep removed) =
    void (canonicalFalseNotTrue (trans (sym (cong isLifecycleAction removed)) lifecycle))

||| Actual selected A/O grouping diamond. Both actor inequality and the
||| registration parent exclusion are discharged from THIS aligned pair.
0 canonicalWorkGroupingActivationOrchestrationDiamond :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (pair : CanonicalWorkGroupingPair name key world error value selected trace) ->
  (PaperActivationStep (workPairLeft pair)) -> (PaperOrchestrationStep (workPairRight pair)) ->
  (LocalRelationalDiamond name key world error value nameEq keyEq (workPairLeft pair) (workPairRight pair))
canonicalWorkGroupingActivationOrchestrationDiamond name key world error value nameEq keyEq protocol selected
  trace premises pair activation orchestration =
    case canonicalWorkOwnedOrchestrationInsertion name key world error value selected
      (workPairRight pair) (workPairRightOwned pair) orchestration of
      (child ** (component ** inserted)) =>
        activationOrchestrationDiamondSpike nameEq keyEq (workPairLeft pair) (workPairRight pair)
          (canonicalSortingPairAligned name key world error value protocol nameEq keyEq trace
            (workPairPrefix pair) (workPairLeft pair) (workPairRight pair) (workPairSuffix pair) (workPairDecomposition pair) premises)
          activation orchestration
          (\same => canonicalWorkObservedPairInsertDistinct name key world error value nameEq keyEq
            (workPairLeft pair) (workPairRight pair)
            (canonicalSortingPairAligned name key world error value protocol nameEq keyEq trace
              (workPairPrefix pair) (workPairLeft pair) (workPairRight pair) (workPairSuffix pair) (workPairDecomposition pair) premises)
            activation (transitionActor (workPairLeft pair)) Refl child (ChildOf selected) component inserted
            (trans same (trans (canonicalTransitionActorActionOwner (workPairRight pair)) (cong actionOwner inserted))))
          (canonicalWorkGroupingParentSafe name key world error value selected pair activation)
          (canonicalSortingPairSourceWellFormed name key world error value protocol nameEq keyEq trace
            (workPairPrefix pair) (workPairLeft pair) (workPairRight pair) (workPairSuffix pair) (workPairDecomposition pair) premises)
          (canonicalSortingPairIndependent name key world error value protocol nameEq keyEq trace
            (workPairPrefix pair) (workPairLeft pair) (workPairRight pair) (workPairSuffix pair) (workPairDecomposition pair) premises)

||| A generated registration is internal in both original and moved traces.
||| No root-placement assumption is used: the action constructor decides it.
0 canonicalWorkRegistrationInternal :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> (child, parent : name) ->
  (component : Component key value world error) ->
  (transitionAction step = OInsert child (ChildOf parent) component) ->
  (RootOrchestrationStep nameEq step) -> Void
canonicalWorkRegistrationInternal name key world error value nameEq step child parent component inserted
  (RootInsertStep rootInserted) =
    canonicalRootChildInsertImpossible name key world error value _ child parent _ component
      (trans (sym rootInserted) inserted)
canonicalWorkRegistrationInternal name key world error value nameEq step child parent component inserted
  (RootRetireStep fiber found rootParent retired) = case trans (sym inserted) retired of Refl impossible
canonicalWorkRegistrationInternal name key world error value nameEq step child parent component inserted
  (RootRemoveStep fiber found rootParent removed) = case trans (sym inserted) removed of Refl impossible

||| All four actual nodes in this A/generated-insertion crossing are internal.
||| The moved labels and activation class come from the same checked diamond.
0 canonicalWorkGroupingActivationOrchestrationExternal :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (pair : CanonicalWorkGroupingPair name key world error value selected trace) ->
  (PaperActivationStep (workPairLeft pair)) -> (PaperOrchestrationStep (workPairRight pair)) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (workPairLeft pair) (workPairRight pair)) ->
  (SameExternalOrchestration nameEq
    (MoreTransitions (workPairLeft pair) (MoreTransitions (workPairRight pair) NoTransitions))
    (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)))
canonicalWorkGroupingActivationOrchestrationExternal name key world error value nameEq keyEq selected
  trace pair activation orchestration diamond =
    case canonicalWorkOwnedOrchestrationInsertion name key world error value selected
      (workPairRight pair) (workPairRightOwned pair) orchestration of
      (child ** (component ** inserted)) =>
        SkipLeftInternal (workPairLeft pair) (MoreTransitions (workPairRight pair) NoTransitions)
          (canonicalLifecycleInternal name key world error value nameEq (workPairLeft pair)
            (canonicalPaperActivationLifecycle name key world error value (workPairLeft pair) activation))
          (SkipLeftInternal (workPairRight pair) NoTransitions
            (canonicalWorkRegistrationInternal name key world error value nameEq (workPairRight pair) child selected component inserted)
            (SkipRightInternal (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)
              (canonicalWorkRegistrationInternal name key world error value nameEq (movedRight diamond) child selected component
                (trans (movedRightAction diamond) inserted))
              (SkipRightInternal (movedLeft diamond) NoTransitions
                (canonicalLifecycleInternal name key world error value nameEq (movedLeft diamond)
                  (canonicalPaperActivationLifecycle name key world error value (movedLeft diamond)
                    (movedLeftActivationBranch diamond activation))) SameExternalOrchestrationEnd)))

||| Genuine sealed grouping result, not a caller-supplied diamond/early target.
||| O6 transports registration discipline and the full replay bundle; the exact
||| source decomposition and external order are derived at this same pair.
0 canonicalWorkGroupingActivationOrchestrationResult :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) -> (selected : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (pair : CanonicalWorkGroupingPair name key world error value selected trace) ->
  (PaperActivationStep (workPairLeft pair)) -> (PaperOrchestrationStep (workPairRight pair)) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (workPairLeft pair) (workPairRight pair) **
    (AdjacentSwapResult name key world error value protocol nameEq keyEq trace
      (workPairPrefix pair) (workPairLeft pair) (workPairRight pair) (workPairSuffix pair) diamond))
canonicalWorkGroupingActivationOrchestrationResult name key world error value nameEq keyEq protocol selected
  trace premises pair activation orchestration =
    (canonicalWorkGroupingActivationOrchestrationDiamond name key world error value nameEq keyEq protocol selected
      trace premises pair activation orchestration **
     adjacentSwapSuffixSpike nameEq keyEq protocol trace (workPairPrefix pair) (workPairLeft pair) (workPairRight pair)
       (workPairSuffix pair) (workPairDecomposition pair) premises
       (canonicalWorkGroupingActivationOrchestrationDiamond name key world error value nameEq keyEq protocol selected
         trace premises pair activation orchestration)
       (canonicalWorkGroupingActivationOrchestrationExternal name key world error value nameEq keyEq selected
         trace pair activation orchestration
         (canonicalWorkGroupingActivationOrchestrationDiamond name key world error value nameEq keyEq protocol selected
           trace premises pair activation orchestration)))

||| Integrate the real A/O grouping result into the existing simultaneous
||| reached worklist update. No target trace or new ready-block claim is supplied.
0 canonicalWorkAdvanceActivationOrchestration :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) -> (selected : name) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (ClosingFreeTraceShape name key world error value nameEq keyEq original) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  (UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (current : CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering) ->
  (pair : CanonicalWorkGroupingPair name key world error value selected (sortingCurrentTrace (workReachedReplay current))) ->
  (PaperActivationStep (workPairLeft pair)) -> (PaperOrchestrationStep (workPairRight pair)) ->
  (CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering)
canonicalWorkAdvanceActivationOrchestration name key world error value nameEq keyEq protocol selected
  original premises shape ordering unique current pair activation orchestration =
    case canonicalWorkGroupingActivationOrchestrationResult name key world error value nameEq keyEq protocol selected
      (sortingCurrentTrace (workReachedReplay current)) (sortingCurrentPremises (workReachedReplay current))
      pair activation orchestration of
      (diamond ** result) => canonicalWorkAcceptAdjacentResult name key world error value nameEq keyEq protocol
        original premises shape ordering unique current (workPairPrefix pair) (workPairLeft pair) (workPairRight pair)
        (workPairSuffix pair)
        (AdjacentActivationOrchestration (workPairLeft pair) (workPairRight pair) activation orchestration) diamond result

||| Whole current-trace rank observation. Non-owned orchestration is a barrier:
||| no rank selector may silently bridge or move an external/unowned node.
||| This is only the observation, not an operational swap or root placement.
0 canonicalWorkRankSegments :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (fixedOrder : List name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> List (List Nat)
canonicalWorkRankSegments name key world error value nameEq fixedOrder NoTransitions = [[]]
canonicalWorkRankSegments name key world error value nameEq fixedOrder
  (MoreTransitions step rest) =
    case (the (Maybe name) (case transitionAction step of
      OInsert child (ChildOf parent) component => Just parent
      LBegin actor => Just actor
      LAdvance actor => Just actor
      LDivert actor => Just actor
      LLeave actor => Just actor
      LUnload actor => Just actor
      _ => Nothing)) of
      Nothing => [] :: canonicalWorkRankSegments name key world error value nameEq fixedOrder rest
      Just owner => case canonicalWorkRankSegments name key world error value nameEq fixedOrder rest of
        [] => [[length (Data.List.takeWhile (\candidate => case decEq @{nameEq} candidate owner of
          Yes same => False
          No distinct => True) fixedOrder)]]
        segment :: later => (length (Data.List.takeWhile (\candidate => case decEq @{nameEq} candidate owner of
          Yes same => False
          No distinct => True) fixedOrder) :: segment) :: later

||| The measure is defined on the WHOLE reached worklist and its SAME fixed
||| order; changing which actor is currently inspected cannot reset it.
||| Decrease across an authentic sealed result still requires the rank-segment
||| transport/operational-choice bridge. No such premise is silently assumed.
0 canonicalWorkGlobalInversionMeasure :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  (current : CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering) -> Nat
canonicalWorkGlobalInversionMeasure name key world error value protocol nameEq keyEq ordering current =
  foldr (+) Z (map rankInversions
    (canonicalWorkRankSegments name key world error value nameEq (orderedSupportNames ordering)
      (sortingCurrentTrace (workReachedReplay current))))

||| The closing-free shape rules out every lifecycle actor missing from the
||| fixed support linearization. This stays true on each reached replay.
0 canonicalSortingCoverage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) -> (order : List name) ->
  ((actor : name) -> Not (Elem actor order) -> NoLifecycleBy actor trace) ->
  LifecycleActorsCovered order trace
canonicalSortingCoverage nameEq NoTransitions order excluded = LifecycleActorsCoveredEnd
canonicalSortingCoverage nameEq (MoreTransitions step rest) order excluded
  with (isLifecycleAction (transitionAction step)) proof observed
  canonicalSortingCoverage nameEq (MoreTransitions step rest) order excluded | False =
    CoveredOrchestrationStep step rest observed (canonicalSortingCoverage nameEq rest order later)
    where
      0 later : (actor : name) -> Not (Elem actor order) -> NoLifecycleBy actor rest
      later actor absent = case excluded actor absent of
        NoLifecycleByStep _ _ _ tail => tail
  canonicalSortingCoverage nameEq (MoreTransitions step rest) order excluded | True =
    case isElem @{nameEq} (transitionActor step) order of
      Yes member => CoveredLifecycleStep step rest observed member
        (canonicalSortingCoverage nameEq rest order later)
      No absent => case excluded (transitionActor step) absent of
        NoLifecycleByStep _ _ reject _ => void (reject observed Refl)
    where
      0 later : (actor : name) -> Not (Elem actor order) -> NoLifecycleBy actor rest
      later actor absent = case excluded actor absent of
        NoLifecycleByStep _ _ _ tail => tail

||| Assemble the terminal result from geometry on the actual reached trace.
||| Coverage, effects, external inputs and registration accounting are derived
||| from the reached invariants and the operational replay; they are not local
||| progress premises.
0 canonicalSortingFinish :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (current : CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering) ->
  CanonicalSortReady name key world error value nameEq keyEq (orderedSupportNames ordering)
    original (sortingCurrentTrace (workReachedReplay current)) ->
  SortedClosingFreeTrace name key world error value protocol nameEq keyEq original ordering
canonicalSortingFinish nameEq keyEq protocol original ordering unique
  (MkCanonicalSortingWorklist replay uniqueNow shape linearization inspection) ready =
  MkSortedClosingFreeTrace (sortingCurrentFinal replay) (sortingCurrentTrace replay)
    (canonicalSortingReplayCorrespondence name key world error value protocol nameEq keyEq replay)
    (sortingReplayDerivation replay) (sortingCurrentPremises replay) (sortingCurrentExternal replay)
    (readyBlock ready)
    (\earlier, later, earlyMember, lateMember, before =>
      sortSeparatedBlocks (readyBlock ready earlier earlyMember) (readyBlock ready later lateMember)
        (readySeparated ready earlier later earlyMember lateMember before))
    (\earlier, later, earlyMember, lateMember, before, earlyPos, latePos, earlyBound, lateBound =>
      canonicalWorkRangePositionsApart
        (transitionCount (traceBeforeBlock (readyBlock ready earlier earlyMember)))
        (S (transitionCount (blockBody (readyBlock ready earlier earlyMember))))
        (transitionCount (traceBeforeBlock (readyBlock ready later lateMember)))
        earlyPos latePos earlyBound (readySeparated ready earlier later earlyMember lateMember before))
    (canonicalSortingCoverage nameEq (sortingCurrentTrace replay) (orderedSupportNames ordering) absentLifecycle)
    (sortInputPlacement nameEq keyEq (sortingCurrentTrace replay) (orderedSupportNames ordering)
      (replayAligned (sortingCurrentPremises replay)) (replayInitialEmpty (sortingCurrentPremises replay)) uniqueNow
      (sortingCurrentExternal replay) (replayedControls (sortingCurrentEndpoint replay)) (readyEarliestRoots ready))
    (MkCanonicalEndpointRelation [] [] (replayedEffects (sortingCurrentEndpoint replay))
      (\actor, _ => controlPointwise (replayedControls (sortingCurrentEndpoint replay)) actor)
      (\actor, withdrawn => void (canonicalElemEmpty withdrawn))
      (\actor, withdrawn => void (canonicalElemEmpty withdrawn)))
    Refl Refl (sortRegistrationTree (sortingReplayDerivation replay) unique uniqueNow)
  where
    0 absentLifecycle : (actor : name) -> Not (Elem actor (orderedSupportNames ordering)) ->
      NoLifecycleBy actor (sortingCurrentTrace replay)
    absentLifecycle actor missing with (isSupported @{nameEq} @{keyEq} actor (sortingCurrentFinal replay)) proof observed
      absentLifecycle actor missing | False = unsupportedTakesNoLifecycle shape actor observed
      absentLifecycle actor missing | True = void (missing (orderComplete linearization actor observed))

||| Extend the whole derivation with a nonempty local route. Only the exact
||| checked target of this route is passed to the next sorting round.
0 canonicalSortingReplayRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal, nextFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (current : CanonicalSortingReplayState name key world error value protocol nameEq keyEq original) ->
  (next : Transitions initial nextFinal) ->
  NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (sortingCurrentTrace current) next ->
  CanonicalSortingReplayState name key world error value protocol nameEq keyEq original
canonicalSortingReplayRoute nameEq keyEq protocol {originalFinal} {nextFinal} original current next route =
  MkCanonicalSortingReplayState nextFinal next
    (canonicalSortingDerivationAppend name key world error value protocol nameEq keyEq
      original (sortingCurrentTrace current) next (sortingReplayDerivation current)
      (nonEmptyToFiniteAdjacentSwapDerivation route))
    (sortReplayedPremises transported)
    (sameExternalOrchestrationTransitiveSpike nameEq (sortingCurrentExternal current) (sortReplayedExternal transported))
    (relationalReplayEndpointTransitiveSpike nameEq keyEq originalFinal
      (sortingCurrentFinal current) nextFinal (sortingCurrentEndpoint current) (sortReplayedEndpoint transported))
  where
    0 transported : SortReplayTransport name key world error value protocol nameEq keyEq (sortingCurrentTrace current) next
    transported = sortReplayTransport (nonEmptyToFiniteAdjacentSwapDerivation route) (sortingCurrentPremises current)

||| Operational admissibility of a requested linearization. Endpoint support
||| alone does not describe transient declarations or root-input barriers.
||| Supply local progress only on reachable traces, not a purported sorted
||| endpoint or a global replay derivation to a supplied schedule.
public export
record ClosingFreeSortStrategy
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, originalFinal : SystemState name key value world error}
  (trace : Transitions initial originalFinal)
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) where
  constructor MkClosingFreeSortStrategy
  0 sortTraceRank : {last : SystemState name key value world error} -> Transitions initial last -> Nat
  0 sortChoose : {last : SystemState name key value world error} ->
    (current : Transitions initial last) ->
    (0 reached : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq trace current) ->
    (0 premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq current) ->
    (0 shape : ClosingFreeTraceShape name key world error value nameEq keyEq current) ->
    (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq current) ->
    (0 orderStillLinearizes : LinearizesSupport name key world error value nameEq keyEq last
      (orderedSupportNames ordering)) ->
    CanonicalSortProgress {nameEq} {keyEq} {protocol} {order = orderedSupportNames ordering}
      trace current sortTraceRank

||| Theorem 73(1), under checked operational progress for the chosen support
||| order. The budget is the rank of the actual initial trace, and it cannot
||| expire at an unsorted trace: every nonterminal route strictly decreases it.
public export
0 sortClosingFreeTraceSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq trace ->
  ClosingFreeTraceShape name key world error value nameEq keyEq trace ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    finalState) ->
  (0 uniqueInsertions : UniqueRawNameInsertions name key world error value
    nameEq keyEq trace) ->
  (0 strategy : ClosingFreeSortStrategy name key world error value protocol nameEq keyEq trace ordering) ->
  SortedClosingFreeTrace name key world error value protocol nameEq keyEq trace
    ordering
sortClosingFreeTraceSpike nameEq keyEq protocol trace premises shape ordering unique strategy =
  walk (sortTraceRank strategy trace)
    (canonicalWorkStart name key world error value nameEq keyEq protocol trace premises shape ordering unique)
    reflexive
  where
    0 inspect : (current : CanonicalSortingWorklist name key world error value protocol nameEq keyEq trace ordering) ->
      CanonicalSortProgress {nameEq} {keyEq} {protocol} {order = orderedSupportNames ordering}
        trace (sortingCurrentTrace (workReachedReplay current)) (sortTraceRank strategy)
    inspect (MkCanonicalSortingWorklist reached currentUnique currentShape currentOrder _) =
      sortChoose strategy (sortingCurrentTrace reached) (sortingReplayDerivation reached)
        (sortingCurrentPremises reached) currentShape currentUnique currentOrder

    0 walk : (fuel : Nat) ->
      (current : CanonicalSortingWorklist name key world error value protocol nameEq keyEq trace ordering) ->
      (0 bounded : LTE (sortTraceRank strategy (sortingCurrentTrace (workReachedReplay current))) fuel) ->
      SortedClosingFreeTrace name key world error value protocol nameEq keyEq trace ordering
    walk Z current bounded = case inspect current of
      SortReady ready => canonicalSortingFinish nameEq keyEq protocol trace ordering unique current ready
      SortAdvance next route decreases => absurd (transitive decreases bounded)
    walk (S fuel) current bounded = case inspect current of
      SortReady ready => canonicalSortingFinish nameEq keyEq protocol trace ordering unique current ready
      SortAdvance next route decreases =>
        walk fuel
          (canonicalWorkInspectReachedDerived name key world error value nameEq keyEq protocol trace premises shape ordering unique
            (canonicalSortingReplayRoute nameEq keyEq protocol trace (workReachedReplay current) next route))
          (fromSuccessor (transitive decreases bounded))
      where
        0 fromSuccessor : LTE (S a) (S b) -> LTE a b
        fromSuccessor (LTESucc proofLTE) = proofLTE

||| A retired endpoint entry cannot occur in the executable least support set.
||| The fixed-point equation exposes retirement before any parent/provider test.
0 canonicalRetiredFiberUnsupported :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (state : SystemState name key value world error) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry state) = Just fiber ->
  retired fiber = True ->
  isSupported @{nameEq} @{keyEq} selected state = False
canonicalRetiredFiberUnsupported nameEq keyEq selected state
  (MkFiber component parent True table lifecycle) found Refl =
    trans (supportSetIsSolution nameEq keyEq state selected)
      (rewrite found in Refl)

||| A missing endpoint entry is likewise absent from the support closure.
0 canonicalAbsentFiberUnsupported :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (state : SystemState name key value world error) ->
  lookupFiber @{nameEq} {name = name} {key = key} {value = value}
    {world = world} {error = error} selected (registry state) = Nothing ->
  isSupported @{nameEq} @{keyEq} selected state = False
canonicalAbsentFiberUnsupported nameEq keyEq selected state absent =
  trans (supportSetIsSolution nameEq keyEq state selected)
    (rewrite absent in Refl)

||| Every endpoint-withdrawn name was already outside original support.
0 canonicalWithdrawnOriginalUnsupported :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (originalFinal, reducedFinal : SystemState name key value world error) ->
  WithdrawnNameResult nameEq selected originalFinal reducedFinal ->
  isSupported @{nameEq} @{keyEq} selected originalFinal = False
canonicalWithdrawnOriginalUnsupported nameEq keyEq selected originalFinal
  reducedFinal
  (VestigialNameWithdrawn fiber found retiredProof notInstalled emptyTable
    absent) =
      canonicalRetiredFiberUnsupported nameEq keyEq selected originalFinal fiber
        found retiredProof
canonicalWithdrawnOriginalUnsupported nameEq keyEq selected originalFinal
  reducedFinal (NameAlreadyAbsent originalAbsent reducedAbsent) =
    canonicalAbsentFiberUnsupported nameEq keyEq selected originalFinal
      originalAbsent

||| Endpoint withdrawal always removes the raw name from the reduced registry.
0 canonicalWithdrawnReducedUnsupported :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (originalFinal, reducedFinal : SystemState name key value world error) ->
  WithdrawnNameResult nameEq selected originalFinal reducedFinal ->
  isSupported @{nameEq} @{keyEq} selected reducedFinal = False
canonicalWithdrawnReducedUnsupported nameEq keyEq selected originalFinal
  reducedFinal
  (VestigialNameWithdrawn fiber found retiredProof notInstalled emptyTable
    absent) =
      canonicalAbsentFiberUnsupported nameEq keyEq selected reducedFinal absent
canonicalWithdrawnReducedUnsupported nameEq keyEq selected originalFinal
  reducedFinal (NameAlreadyAbsent originalAbsent reducedAbsent) =
    canonicalAbsentFiberUnsupported nameEq keyEq selected reducedFinal
      reducedAbsent

||| Boolean equality from the two positive directions used by a pair of
||| linearizations over the same order.
0 canonicalBoolSameFromTrueMaps :
  (left, right : Bool) ->
  (left = True -> right = True) ->
  (right = True -> left = True) ->
  left = right
canonicalBoolSameFromTrueMaps False False forward backward = Refl
canonicalBoolSameFromTrueMaps False True forward backward =
  case backward Refl of Refl impossible
canonicalBoolSameFromTrueMaps True False forward backward =
  case forward Refl of Refl impossible
canonicalBoolSameFromTrueMaps True True forward backward = Refl

0 canonicalSharedOrderSupportForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  {order : List name} ->
  LinearizesSupport name key world error value nameEq keyEq originalFinal order ->
  LinearizesSupport name key world error value nameEq keyEq reducedFinal order ->
  (selected : name) ->
  isSupported @{nameEq} @{keyEq} selected originalFinal = True ->
  isSupported @{nameEq} @{keyEq} selected reducedFinal = True
canonicalSharedOrderSupportForward originalLinearization reducedLinearization
  selected supported =
    orderSound reducedLinearization selected
      (orderComplete originalLinearization selected supported)

0 canonicalSharedOrderSupportBackward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  {order : List name} ->
  LinearizesSupport name key world error value nameEq keyEq originalFinal order ->
  LinearizesSupport name key world error value nameEq keyEq reducedFinal order ->
  (selected : name) ->
  isSupported @{nameEq} @{keyEq} selected reducedFinal = True ->
  isSupported @{nameEq} @{keyEq} selected originalFinal = True
canonicalSharedOrderSupportBackward originalLinearization reducedLinearization
  selected supported =
    orderSound originalLinearization selected
      (orderComplete reducedLinearization selected supported)

0 canonicalSharedOrderSupportSame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  {order : List name} ->
  LinearizesSupport name key world error value nameEq keyEq originalFinal order ->
  LinearizesSupport name key world error value nameEq keyEq reducedFinal order ->
  (selected : name) ->
  isSupported @{nameEq} @{keyEq} selected originalFinal =
    isSupported @{nameEq} @{keyEq} selected reducedFinal
canonicalSharedOrderSupportSame {nameEq} {keyEq} {originalFinal} {reducedFinal}
  originalLinearization reducedLinearization selected =
    canonicalBoolSameFromTrueMaps
      (isSupported @{nameEq} @{keyEq} selected originalFinal)
      (isSupported @{nameEq} @{keyEq} selected reducedFinal)
      (canonicalSharedOrderSupportForward originalLinearization
        reducedLinearization selected)
      (canonicalSharedOrderSupportBackward originalLinearization
        reducedLinearization selected)

||| A support truth excludes membership in any list whose members are known
||| unsupported at that same endpoint.
0 canonicalSupportedNotElem :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {state : SystemState name key value world error} -> {withdrawn : List name} ->
  ((member : Elem selected withdrawn) ->
    isSupported @{nameEq} @{keyEq} selected state = False) ->
  isSupported @{nameEq} @{keyEq} selected state = True ->
  Not (Elem selected withdrawn)
canonicalSupportedNotElem unsupported supported member =
  canonicalFalseNotTrue (trans (sym (unsupported member)) supported)

0 canonicalOrderedNameOutsideWithdrawals :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  {order : List name} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  (originalLinearization : LinearizesSupport name key world error value nameEq
    keyEq originalFinal order) ->
  Elem selected order ->
  Not (Elem selected (endpointWithdrawnNames endpoint))
canonicalOrderedNameOutsideWithdrawals {nameEq} {keyEq} {selected}
  {originalFinal} {reducedFinal} endpoint originalLinearization selectedIn =
    canonicalSupportedNotElem
      (canonicalWithdrawnOriginalUnsupported nameEq keyEq selected originalFinal
        reducedFinal . endpointNamesWithdrawn endpoint selected)
      (orderSound originalLinearization selected selectedIn)

||| Producer-owned exact target lookup used to keep a transported edge's fiber,
||| lookup equation, and control proof correlated without repeated elimination.
record CanonicalOutsideFiberForward
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (selected : name)
  (originalFinal, reducedFinal : SystemState name key value world error)
  (fiber : Fiber name key value world error) where
  constructor MkCanonicalOutsideFiberForward
  forwardTargetFiber : Fiber name key value world error
  0 forwardTargetFound : lookupFiber @{nameEq} selected
    (registry reducedFinal) = Just forwardTargetFiber
  0 forwardTargetControls : FiberControlRelated fiber forwardTargetFiber

||| Outside the withdrawal list, endpoint control equivalence produces the
||| exact matching target fiber and its static-control relation.
0 canonicalOutsideFiberForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  Not (Elem selected (endpointWithdrawnNames endpoint)) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry originalFinal) = Just fiber ->
  CanonicalOutsideFiberForward name key world error value nameEq selected
    originalFinal reducedFinal fiber
canonicalOutsideFiberForward {nameEq} {selected} {originalFinal} {reducedFinal}
  endpoint outside fiber found =
    case foreignControlLookupFound nameEq selected (registry originalFinal)
      (registry reducedFinal) fiber found
      (endpointControlsOutside endpoint selected outside) of
      MkForeignRelatedFiberFound targetFiber targetFound controls =>
        MkCanonicalOutsideFiberForward targetFiber targetFound controls

||| The same exact lookup package is available from the reduced endpoint back
||| to the original endpoint by symmetry of the pointwise control relation.
0 canonicalOutsideFiberBackward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  Not (Elem selected (endpointWithdrawnNames endpoint)) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry reducedFinal) = Just fiber ->
  (sourceFiber : Fiber name key value world error **
   (lookupFiber @{nameEq} selected (registry originalFinal) = Just sourceFiber,
    FiberControlRelated sourceFiber fiber))
canonicalOutsideFiberBackward {nameEq} {selected} {originalFinal} {reducedFinal}
  endpoint outside fiber found =
    case foreignControlLookupFound nameEq selected (registry reducedFinal)
      (registry originalFinal) fiber found
      (fiberControlMaybeSymmetric
        (endpointControlsOutside endpoint selected outside)) of
      MkForeignRelatedFiberFound sourceFiber sourceFound controls =>
        (sourceFiber ** (sourceFound, fiberControlSymmetric controls))

||| Control-related fibers retain the exact static component.
0 canonicalFiberComponentSame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {left, right : Fiber name key value world error} ->
  FiberControlRelated left right -> fiberComponent left = fiberComponent right
canonicalFiberComponentSame
  (FibersControlRelated leftParent rightParent leftRetired rightRetired leftTable
    rightTable leftLifecycle rightLifecycle parentSame retiredSame
    lifecycleSame) = Refl

||| Control-related fibers retain their exact registration parent.
0 canonicalFiberParentSame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {left, right : Fiber name key value world error} ->
  (controls : FiberControlRelated left right) ->
  fiberParent left = fiberParent right
canonicalFiberParentSame
  (FibersControlRelated leftParent rightParent leftRetired rightRetired leftTable
    rightTable leftLifecycle rightLifecycle parentSame retiredSame
    lifecycleSame) = parentSame

||| Apply reduced input placement to the exact forward fiber package.
0 canonicalChildPlacementFromForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  {order : List name} ->
  {initial, inputFinal, canonicalFinal : SystemState name key value world error} ->
  {0 inputOriginal : Transitions initial inputFinal} ->
  {canonical : Transitions initial canonicalFinal} ->
  (placement : CanonicalInputPlacement name key world error value nameEq keyEq
    reducedFinal order inputOriginal canonical) ->
  (selected, parent : name) ->
  (selectedIn : Elem selected order) ->
  (fiber : Fiber name key value world error) ->
  (forward : CanonicalOutsideFiberForward name key world error value nameEq
    selected originalFinal reducedFinal fiber) ->
  fiberParent fiber = ChildOf parent ->
  (component : Component key value world error **
   birth : LocatedGeneratedRegistration selected parent component canonical **
   (lookupFiber @{nameEq} {name = name} {key = key} {value = value}
      {world = world} {error = error} selected
      (registry (registrationBefore birth)) = Nothing,
    (action : Action name key value world error) ->
    (lifecycle : LocatedActionOccurrence action canonical) ->
    isLifecycleAction action = True -> actionOwner action = selected ->
    LT (registrationOrdinal birth) (locatedActionOrdinal lifecycle)))
canonicalChildPlacementFromForward placement selected parent selectedIn fiber
  forward childParent =
    childGenerationBeforeOwnLifecycle placement selected parent selectedIn
      (forwardTargetFiber forward) (forwardTargetFound forward)
      (trans (sym (canonicalFiberParentSame
        (forwardTargetControls forward))) childParent)

||| Forward the original endpoint child lookup once the chosen-order support
||| proof excludes its name from the withdrawal set.
0 canonicalChildPlacementToOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  {order : List name} ->
  {initial, inputFinal, canonicalFinal : SystemState name key value world error} ->
  {0 inputOriginal : Transitions initial inputFinal} ->
  {canonical : Transitions initial canonicalFinal} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  (originalLinearization : LinearizesSupport name key world error value nameEq
    keyEq originalFinal order) ->
  (placement : CanonicalInputPlacement name key world error value nameEq keyEq
    reducedFinal order inputOriginal canonical) ->
  (selected, parent : name) ->
  (selectedIn : Elem selected order) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry originalFinal) = Just fiber ->
  fiberParent fiber = ChildOf parent ->
  (component : Component key value world error **
   birth : LocatedGeneratedRegistration selected parent component canonical **
   (lookupFiber @{nameEq} {name = name} {key = key} {value = value}
      {world = world} {error = error} selected
      (registry (registrationBefore birth)) = Nothing,
    (action : Action name key value world error) ->
    (lifecycle : LocatedActionOccurrence action canonical) ->
    isLifecycleAction action = True -> actionOwner action = selected ->
    LT (registrationOrdinal birth) (locatedActionOrdinal lifecycle)))
canonicalChildPlacementToOriginal endpoint originalLinearization placement
  selected parent selectedIn fiber found childParent =
    canonicalChildPlacementFromForward placement selected parent selectedIn fiber
      (canonicalOutsideFiberForward endpoint
        (canonicalOrderedNameOutsideWithdrawals endpoint originalLinearization
          selectedIn) fiber found)
      childParent

0 canonicalInputPlacementToOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  {order : List name} ->
  {initial, inputFinal, canonicalFinal : SystemState name key value world error} ->
  {0 inputOriginal : Transitions initial inputFinal} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  (originalLinearization : LinearizesSupport name key world error value nameEq
    keyEq originalFinal order) ->
  (canonical : Transitions initial canonicalFinal) ->
  CanonicalInputPlacement name key world error value nameEq keyEq reducedFinal
    order inputOriginal canonical ->
  CanonicalInputPlacement name key world error value nameEq keyEq originalFinal
    order inputOriginal canonical
canonicalInputPlacementToOriginal endpoint originalLinearization canonical
  placement =
    MkCanonicalInputPlacement (placementExternalInputsSame placement)
      (rootGenerationEarliestAvailable placement)
      (rootGenerationFresh placement)
      (rootGenerationBeforeOwnLifecycle placement)
      (canonicalChildPlacementToOriginal endpoint originalLinearization placement)

||| Rebuild one precedence edge from two producer-owned exact target lookups.
0 canonicalPrecedenceEdgeForwardFromFibers :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {lower, upper : name} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  (edge : PrecedenceEdge nameEq lower upper originalFinal) ->
  (lowerTarget : CanonicalOutsideFiberForward name key world error value nameEq
    lower originalFinal reducedFinal (providerFiber edge)) ->
  (upperTarget : CanonicalOutsideFiberForward name key world error value nameEq
    upper originalFinal reducedFinal (consumerFiber edge)) ->
  PrecedenceEdge nameEq lower upper reducedFinal
canonicalPrecedenceEdgeForwardFromFibers edge lowerTarget upperTarget =
  MkPrecedenceEdge (edgeKey edge) (forwardTargetFiber lowerTarget)
    (forwardTargetFiber upperTarget) (forwardTargetFound lowerTarget)
    (forwardTargetFound upperTarget)
    (replace
      {p = \component => Elem (edgeKey edge)
        (dependencies (componentProvisions component))}
      (canonicalFiberComponentSame (forwardTargetControls lowerTarget))
      (providerDeclares edge))
    (replace
      {p = \component => Elem (edgeKey edge)
        (dependencies (componentDependencies component))}
      (canonicalFiberComponentSame (forwardTargetControls upperTarget))
      (consumerDeclares edge))

||| Transport a precedence edge whose two endpoint actors are known outside the
||| raw withdrawal list.
0 canonicalPrecedenceEdgeForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {lower, upper : name} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  Not (Elem lower (endpointWithdrawnNames endpoint)) ->
  Not (Elem upper (endpointWithdrawnNames endpoint)) ->
  PrecedenceEdge nameEq lower upper originalFinal ->
  PrecedenceEdge nameEq lower upper reducedFinal
canonicalPrecedenceEdgeForward endpoint lowerOutside upperOutside edge =
  canonicalPrecedenceEdgeForwardFromFibers edge
    (canonicalOutsideFiberForward endpoint lowerOutside (providerFiber edge)
      (providerFound edge))
    (canonicalOutsideFiberForward endpoint upperOutside (consumerFiber edge)
      (consumerFound edge))

||| Rebuild one parent edge from the child actor's exact target lookup.
0 canonicalParentEdgeForwardFromFiber :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {parent, child : name} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  (edge : ParentSupportEdge nameEq parent child originalFinal) ->
  (childTarget : CanonicalOutsideFiberForward name key world error value nameEq
    child originalFinal reducedFinal (childFiber edge)) ->
  ParentSupportEdge nameEq parent child reducedFinal
canonicalParentEdgeForwardFromFiber edge childTarget =
  MkParentSupportEdge (forwardTargetFiber childTarget)
    (forwardTargetFound childTarget)
    (trans (sym (canonicalFiberParentSame
      (forwardTargetControls childTarget))) (childParent edge))

||| Transport a parent edge when its child is outside the raw withdrawal list.
0 canonicalParentEdgeForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {parent, child : name} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  Not (Elem child (endpointWithdrawnNames endpoint)) ->
  ParentSupportEdge nameEq parent child originalFinal ->
  ParentSupportEdge nameEq parent child reducedFinal
canonicalParentEdgeForward endpoint childOutside edge =
  canonicalParentEdgeForwardFromFiber edge
    (canonicalOutsideFiberForward endpoint childOutside (childFiber edge)
      (childFound edge))

||| Transport either half of Equation 62 between the endpoint registries.
0 canonicalSupportEdgeForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {lower, upper : name} ->
  {originalFinal, reducedFinal : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  Not (Elem lower (endpointWithdrawnNames endpoint)) ->
  Not (Elem upper (endpointWithdrawnNames endpoint)) ->
  SupportEdge nameEq originalFinal lower upper ->
  SupportEdge nameEq reducedFinal lower upper
canonicalSupportEdgeForward endpoint lowerOutside upperOutside
  (SupportPrecedence edge) =
    SupportPrecedence (canonicalPrecedenceEdgeForward endpoint lowerOutside
      upperOutside edge)
canonicalSupportEdgeForward endpoint lowerOutside upperOutside
  (SupportParent edge) =
    SupportParent (canonicalParentEdgeForward endpoint upperOutside edge)

||| Prove all support/parent/input-placement transport from the cumulative
||| endpoint relation and exact generated-registration accounting.
public export
0 canonicalSupportTransportSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, originalFinal, reducedFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (reduced : Transitions initial reducedFinal) ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal reducedFinal) ->
  CanonicalRegistrationCorrespondence original reduced
    (endpointWithdrawnGenerations endpoint) ->
  (order : List name) ->
  LinearizesSupport name key world error value nameEq keyEq reducedFinal order ->
  LinearizesSupport name key world error value nameEq keyEq originalFinal order ->
  CanonicalSupportTransport name key world error value nameEq keyEq originalFinal
    reducedFinal endpoint order
canonicalSupportTransportSpike nameEq keyEq original reduced endpoint tree order
  reducedLinearization originalLinearization =
    MkCanonicalSupportTransport
      (canonicalSharedOrderSupportSame originalLinearization
        reducedLinearization)
      originalLinearization
      (canonicalInputPlacementToOriginal endpoint originalLinearization)

||| Research-only authenticity companion for the immutable CP3 registration
||| tree.  It states exact occurrence equality, not merely equal birth ordinals:
||| the tree map must be the origin chosen by the deletion/sorting action replay.
||| Its indices make the proof unusable after replacing either the tree or the
||| occurrence correspondence.
public export
record AuthenticatedCanonicalRegistrationMap
  (name, key, world, error : Type) (value : key -> Type)
  {initial, originalFinal, canonicalFinal :
    SystemState name key value world error}
  (original : Transitions initial originalFinal)
  (canonical : Transitions initial canonicalFinal)
  (withdrawn : List (RegistrationGeneration name))
  (tree : CanonicalRegistrationCorrespondence original canonical withdrawn)
  (occurrences : ActionRegistrationReplayCorrespondence name key world error value
    original canonical) where
  constructor MkAuthenticatedCanonicalRegistrationMap
  0 canonicalOriginIsReplayOrigin :
    {child, parent : name} ->
    {component : Component key value world error} ->
    (occurrence : LocatedGeneratedRegistration child parent component canonical) ->
    canonicalToOriginal tree occurrence =
      replayGeneratedRegistrationOrigin occurrences occurrence

||| The exact occurrence correspondence constructed by deletion followed by
||| sorting.  There is no caller-selected intermediate map at this boundary.
public export
0 deletionSortingOccurrenceCorrespondence :
  (reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original) ->
  {ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)} ->
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering) ->
  ActionRegistrationReplayCorrespondence name key world error value original
    (sortedTrace sorted)
deletionSortingOccurrenceCorrespondence reduction sorted =
  composeActionRegistrationReplayCorrespondence
    (reductionOccurrenceCorrespondence reduction)
    (sortingOccurrenceCorrespondence sorted)

||| Ordinary CP3 registration-accounting laws stated directly over the exact
||| deletion/sorting occurrence fold.  They contain no strong-authentication
||| equality and no `OneTraceOrchestrationAccounting` value.
public export
record CanonicalReplayAccountingLaws
  (name, key, world, error : Type) (value : key -> Type)
  {initial, originalFinal, canonicalFinal :
    SystemState name key value world error}
  (original : Transitions initial originalFinal)
  (canonical : Transitions initial canonicalFinal)
  (withdrawn : List (RegistrationGeneration name))
  (occurrences : ActionRegistrationReplayCorrespondence name key world error value
    original canonical) where
  constructor MkCanonicalReplayAccountingLaws
  replayOriginalRegistrationAccounted :
    {child, parent : name} ->
    {component : Component key value world error} ->
    (occurrence : LocatedGeneratedRegistration child parent component original) ->
    Either (Elem (registrationGeneration occurrence) withdrawn)
      (canonicalOccurrence : LocatedGeneratedRegistration child parent component
        canonical **
       registrationGeneration
         (replayGeneratedRegistrationOrigin occurrences canonicalOccurrence) =
       registrationGeneration occurrence)
  0 replayCanonicalOccurrenceInjective :
    {child, parent : name} ->
    {component : Component key value world error} ->
    (leftOccurrence, rightOccurrence : LocatedGeneratedRegistration child parent
      component canonical) ->
    registrationGeneration (replayGeneratedRegistrationOrigin occurrences
      leftOccurrence) =
    registrationGeneration (replayGeneratedRegistrationOrigin occurrences
      rightOccurrence) ->
    registrationGeneration leftOccurrence = registrationGeneration rightOccurrence
  0 replayWithdrawnRegistrationRemoved :
    (generation : RegistrationGeneration name) -> Elem generation withdrawn ->
    (parent : name ** component : Component key value world error **
     occurrence : LocatedGeneratedRegistration (generationName generation)
       parent component original **
     (registrationGeneration occurrence = generation,
      (canonicalParent : name) ->
      (canonicalComponent : Component key value world error) ->
      (canonicalOccurrence : LocatedGeneratedRegistration
        (generationName generation) canonicalParent canonicalComponent canonical) ->
      registrationGeneration (replayGeneratedRegistrationOrigin occurrences
        canonicalOccurrence) = generation -> Void))

||| Construct the immutable CP3 tree by definition from the occurrence fold.
||| Consequently the strong authentication proof below is `Refl`.
public export
0 canonicalRegistrationTreeFromReplay :
  (occurrences : ActionRegistrationReplayCorrespondence name key world error value
    original canonical) ->
  (laws : CanonicalReplayAccountingLaws name key world error value original
    canonical withdrawn occurrences) ->
  CanonicalRegistrationCorrespondence original canonical withdrawn
canonicalRegistrationTreeFromReplay occurrences laws =
  MkCanonicalRegistrationCorrespondence
    (replayGeneratedRegistrationOrigin occurrences)
    (replayOriginalRegistrationAccounted laws)
    (replayCanonicalOccurrenceInjective laws)
    (replayWithdrawnRegistrationRemoved laws)

public export
0 replayConstructedTreeAuthentication :
  (occurrences : ActionRegistrationReplayCorrespondence name key world error value
    original canonical) ->
  (laws : CanonicalReplayAccountingLaws name key world error value original
    canonical withdrawn occurrences) ->
  AuthenticatedCanonicalRegistrationMap name key world error value original
    canonical withdrawn (canonicalRegistrationTreeFromReplay occurrences laws)
    occurrences
replayConstructedTreeAuthentication occurrences laws =
  MkAuthenticatedCanonicalRegistrationMap (\occurrence => Refl)

||| Full external/generated orchestration accounting through deletion followed
||| by sorting.  The registration map is authenticated against the exact
||| composed occurrence replay produced by those same indexed fold outputs.
public export
record OneTraceOrchestrationAccounting
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, originalFinal : SystemState name key value world error}
  (original : Transitions initial originalFinal)
  (reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original)
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction))
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering) where
  constructor MkOneTraceOrchestrationAccounting
  accountedEndpoint : CanonicalEndpointRelation name key world error value
    nameEq keyEq originalFinal (sortedFinal sorted)
  0 accountedWithdrawnExact : endpointWithdrawnGenerations accountedEndpoint =
    endpointWithdrawnGenerations (cumulativeEndpoint reduction)
  accountedExternalInputs : SameExternalOrchestration nameEq original
    (sortedTrace sorted)
  accountedGeneratedRegistrations : CanonicalRegistrationCorrespondence original
    (sortedTrace sorted) (endpointWithdrawnGenerations accountedEndpoint)
  accountedRegistrationAuthentication : AuthenticatedCanonicalRegistrationMap
    name key world error value original (sortedTrace sorted)
    (endpointWithdrawnGenerations accountedEndpoint)
    accountedGeneratedRegistrations
    (deletionSortingOccurrenceCorrespondence reduction sorted)

||| Checked strong-authentication producer from the raw fold and ordinary CP3
||| accounting laws.  This function does not assume the result accounting value.
public export
0 assembleOneTraceAccountingFromReplay :
  {initial, originalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)) ->
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering) ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal (sortedFinal sorted)) ->
  endpointWithdrawnGenerations endpoint =
    endpointWithdrawnGenerations (cumulativeEndpoint reduction) ->
  SameExternalOrchestration nameEq original (sortedTrace sorted) ->
  (laws : CanonicalReplayAccountingLaws name key world error value original
    (sortedTrace sorted) (endpointWithdrawnGenerations endpoint)
    (deletionSortingOccurrenceCorrespondence reduction sorted)) ->
  OneTraceOrchestrationAccounting name key world error value protocol nameEq keyEq
    original reduction ordering sorted
assembleOneTraceAccountingFromReplay reduction ordering sorted endpoint exact
  external laws =
    MkOneTraceOrchestrationAccounting endpoint exact external
      (canonicalRegistrationTreeFromReplay
        (deletionSortingOccurrenceCorrespondence reduction sorted) laws)
      (replayConstructedTreeAuthentication
        (deletionSortingOccurrenceCorrespondence reduction sorted) laws)

||| Abstract O16 assembler only.  It assumes the hard deletion reduction, sorting
||| derivation, two located births, singleton withdrawal, and every ordinary CP3
||| replay-accounting law.  It calibrates dependent packaging and Refl
||| authentication but is explicitly not a concrete nontrivial producer fixture.
public export
record AbstractTwoBirthOneWithdrawalAssembly
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, originalFinal : SystemState name key value world error}
  (original : Transitions initial originalFinal)
  (reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original)
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction))
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering) where
  constructor MkAbstractTwoBirthOneWithdrawalAssembly
  fixtureEndpoint : CanonicalEndpointRelation name key world error value nameEq
    keyEq originalFinal (sortedFinal sorted)
  fixtureWithdrawnGeneration : RegistrationGeneration name
  0 fixtureOneWithdrawal : endpointWithdrawnGenerations fixtureEndpoint =
    [fixtureWithdrawnGeneration]
  0 fixtureWithdrawalMatchesReduction :
    endpointWithdrawnGenerations fixtureEndpoint =
      endpointWithdrawnGenerations (cumulativeEndpoint reduction)
  fixtureExternalInputs : SameExternalOrchestration nameEq original
    (sortedTrace sorted)
  fixtureFirstChild : name
  fixtureFirstParent : name
  fixtureFirstComponent : Component key value world error
  fixtureFirstBirth : LocatedGeneratedRegistration fixtureFirstChild
    fixtureFirstParent fixtureFirstComponent (sortedTrace sorted)
  fixtureSecondChild : name
  fixtureSecondParent : name
  fixtureSecondComponent : Component key value world error
  fixtureSecondBirth : LocatedGeneratedRegistration fixtureSecondChild
    fixtureSecondParent fixtureSecondComponent (sortedTrace sorted)
  0 fixtureOriginalBirthsDistinct : Not
    (registrationGeneration (replayGeneratedRegistrationOrigin
      (deletionSortingOccurrenceCorrespondence reduction sorted)
      fixtureFirstBirth) =
     registrationGeneration (replayGeneratedRegistrationOrigin
      (deletionSortingOccurrenceCorrespondence reduction sorted)
      fixtureSecondBirth))
  fixtureReplayAccountingLaws : CanonicalReplayAccountingLaws name key world
    error value original (sortedTrace sorted)
    (endpointWithdrawnGenerations fixtureEndpoint)
    (deletionSortingOccurrenceCorrespondence reduction sorted)

||| Construct the abstract assembly record from its complete raw telescope.
||| Neither the assembly nor final accounting is accepted as input, but the hard
||| deletion/sorting and CP3 laws remain premises.
public export
0 assembleAbstractTwoBirthOneWithdrawalAssembly :
  {initial, originalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} ->
  {reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original} ->
  {ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)} ->
  {sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal (sortedFinal sorted)) ->
  (withdrawn : RegistrationGeneration name) ->
  endpointWithdrawnGenerations endpoint = [withdrawn] ->
  endpointWithdrawnGenerations endpoint =
    endpointWithdrawnGenerations (cumulativeEndpoint reduction) ->
  (external : SameExternalOrchestration nameEq original (sortedTrace sorted)) ->
  (firstChild, firstParent : name) ->
  (firstComponent : Component key value world error) ->
  (firstBirth : LocatedGeneratedRegistration firstChild firstParent firstComponent
    (sortedTrace sorted)) ->
  (secondChild, secondParent : name) ->
  (secondComponent : Component key value world error) ->
  (secondBirth : LocatedGeneratedRegistration secondChild secondParent
    secondComponent (sortedTrace sorted)) ->
  Not (registrationGeneration (replayGeneratedRegistrationOrigin
    (deletionSortingOccurrenceCorrespondence reduction sorted) firstBirth) =
    registrationGeneration (replayGeneratedRegistrationOrigin
      (deletionSortingOccurrenceCorrespondence reduction sorted) secondBirth)) ->
  (laws : CanonicalReplayAccountingLaws name key world error value original
    (sortedTrace sorted) (endpointWithdrawnGenerations endpoint)
    (deletionSortingOccurrenceCorrespondence reduction sorted)) ->
  AbstractTwoBirthOneWithdrawalAssembly name key world error value protocol nameEq keyEq
    original reduction ordering sorted
assembleAbstractTwoBirthOneWithdrawalAssembly endpoint withdrawn one exact external
  firstChild firstParent firstComponent firstBirth secondChild secondParent
  secondComponent secondBirth distinct laws =
    MkAbstractTwoBirthOneWithdrawalAssembly endpoint withdrawn one exact external
      firstChild firstParent firstComponent firstBirth secondChild secondParent
      secondComponent secondBirth distinct laws

public export
0 abstractTwoBirthOneWithdrawalAccounting :
  (fixture : AbstractTwoBirthOneWithdrawalAssembly name key world error value protocol
    nameEq keyEq original reduction ordering sorted) ->
  OneTraceOrchestrationAccounting name key world error value protocol nameEq keyEq
    original reduction ordering sorted
abstractTwoBirthOneWithdrawalAccounting {reduction} {ordering} {sorted} fixture =
  assembleOneTraceAccountingFromReplay reduction ordering sorted
    (fixtureEndpoint fixture) (fixtureWithdrawalMatchesReduction fixture)
    (fixtureExternalInputs fixture) (fixtureReplayAccountingLaws fixture)

public export
0 deletionSortingOrchestrationAccountingSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)) ->
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering) ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq
    originalFinal (sortedFinal sorted)) ->
  endpointWithdrawnGenerations endpoint =
    endpointWithdrawnGenerations (cumulativeEndpoint reduction) ->
  CanonicalReplayAccountingLaws name key world error value original
    (sortedTrace sorted) (endpointWithdrawnGenerations endpoint)
    (deletionSortingOccurrenceCorrespondence reduction sorted) ->
  OneTraceOrchestrationAccounting name key world error value protocol nameEq keyEq
    original reduction ordering sorted
deletionSortingOrchestrationAccountingSpike nameEq keyEq protocol original
  reduction ordering sorted endpoint exact laws =
    assembleOneTraceAccountingFromReplay reduction ordering sorted endpoint exact
      (sameExternalOrchestrationTransitiveSpike nameEq
        (reductionSameExternalInputs reduction) (sortedSameInputs sorted))
      laws

||| Recover the producer-owned history entry behind one membership in its
||| projected generation list.
0 canonicalElemMapPreimage :
  {source, target : Type} -> {project : source -> target} ->
  {selected : target} -> {entries : List source} ->
  Elem selected (map project entries) ->
  (entry : source ** (Elem entry entries, project entry = selected))
canonicalElemMapPreimage {entries = entry :: rest} Here =
  (entry ** (Here, Refl))
canonicalElemMapPreimage {entries = entry :: rest} (There later) =
  case canonicalElemMapPreimage later of
    (found ** (foundIn, exact)) => (found ** (There foundIn, exact))

0 canonicalAccountedGenerationInHistoryMap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, originalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} ->
  {reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original} ->
  {ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)} ->
  {sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering} ->
  (accounting : OneTraceOrchestrationAccounting name key world error value
    protocol nameEq keyEq original reduction ordering sorted) ->
  (generation : RegistrationGeneration name) ->
  Elem generation (endpointWithdrawnGenerations
    (accountedEndpoint accounting)) ->
  Elem generation (map
    DGamma.CP5ConfluenceDeletionChainSpike.classifiedGeneration
    (deletionGenerationHistory reduction))
canonicalAccountedGenerationInHistoryMap {reduction} accounting generation
  member =
    replace {p = \generations => Elem generation generations}
      (sym (deletionHistoryAligned reduction))
      (replace {p = \generations => Elem generation generations}
        (accountedWithdrawnExact accounting) member)

0 canonicalAccountedGenerationClassified :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, originalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} ->
  {reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original} ->
  {ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)} ->
  {sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering} ->
  (accounting : OneTraceOrchestrationAccounting name key world error value
    protocol nameEq keyEq original reduction ordering sorted) ->
  (generation : RegistrationGeneration name) ->
  Elem generation (endpointWithdrawnGenerations
    (accountedEndpoint accounting)) ->
  DeletedGenerationClassification name key world error value nameEq original
    generation
canonicalAccountedGenerationClassified {reduction} accounting generation member =
  case canonicalElemMapPreimage
    {source = (candidate : RegistrationGeneration name **
      DeletedGenerationClassification name key world error value nameEq original
        candidate)}
    {target = RegistrationGeneration name}
    {project = DGamma.CP5ConfluenceDeletionChainSpike.classifiedGeneration}
    (canonicalAccountedGenerationInHistoryMap accounting generation member) of
    ((stored ** classification) ** (storedIn, exact)) =>
      replace
        {p = \candidate => DeletedGenerationClassification name key world error
          value nameEq original candidate}
        exact classification

||| Erased producer schedule used to seal the runtime schedule stored by the
||| bridge-facing capital.  All proof fields come from the exact indexed chain.
public export
0 producerCanonicalSchedule :
  (premises : CanonicalizationPremises name key world error value protocol
    nameEq keyEq original) ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)) ->
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering) ->
  (supportTransport : CanonicalSupportTransport name key world error value
    nameEq keyEq originalFinal (reducedFinal reduction)
      (cumulativeEndpoint reduction) (orderedSupportNames ordering)) ->
  (accounting : OneTraceOrchestrationAccounting name key world error value
    protocol nameEq keyEq original reduction ordering sorted) ->
  CanonicalSchedule name key world error value protocol nameEq keyEq original
producerCanonicalSchedule premises reduction ordering sorted supportTransport
  accounting =
    MkCanonicalSchedule
      (sortedFinal sorted)
      (sortedTrace sorted)
      (accountedExternalInputs accounting)
      (replayDiscipline (chainReplayCapital premises))
      (replayDiscipline (sortedPremises sorted))
      (orderedSupportNames ordering)
      (originalSupportLinearization supportTransport)
      (sortedBlock sorted)
      (sortedBlocksFollowOrder sorted)
      (sortedLifecycleCoverage sorted)
      (MkCanonicalInputPlacement (accountedExternalInputs accounting)
        (rootGenerationEarliestAvailable (inputPlacementToOriginal supportTransport
          (sortedTrace sorted) (sortedInputPlacement sorted)))
        (rootGenerationFresh (inputPlacementToOriginal supportTransport
          (sortedTrace sorted) (sortedInputPlacement sorted)))
        (rootGenerationBeforeOwnLifecycle (inputPlacementToOriginal supportTransport
          (sortedTrace sorted) (sortedInputPlacement sorted)))
        (childGenerationBeforeOwnLifecycle (inputPlacementToOriginal supportTransport
          (sortedTrace sorted) (sortedInputPlacement sorted))))
      (accountedEndpoint accounting)
      (accountedGeneratedRegistrations accounting)

||| Bridge-facing capital preserves the exact producer chain.  No canonical
||| schedule, occurrence correspondence, or authentication pair is freely stored:
||| every trusted consumer projection below is definitionally reconstructed from
||| these deletion, ordering, sorting, and accounting values.
public export
record IndependentCanonicalSchedule
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, originalFinal : SystemState name key value world error}
  (original : Transitions initial originalFinal) where
  constructor MkIndependentCanonicalSchedule
  capitalPremises : CanonicalizationPremises name key world error value protocol
    nameEq keyEq original
  capitalReduction : ClosingFreeReduction name key world error value protocol
    nameEq keyEq original
  capitalOrdering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal capitalReduction)
  capitalSorted : SortedClosingFreeTrace name key world error value protocol
    nameEq keyEq (reducedTrace capitalReduction) capitalOrdering
  capitalSupportTransport : CanonicalSupportTransport name key world error value
    nameEq keyEq originalFinal (reducedFinal capitalReduction)
      (cumulativeEndpoint capitalReduction)
      (orderedSupportNames capitalOrdering)
  capitalAccounting : OneTraceOrchestrationAccounting name key world error value
    protocol nameEq keyEq original capitalReduction capitalOrdering capitalSorted
  capitalCanonicalSchedule : CanonicalSchedule name key world error value protocol
    nameEq keyEq original
  0 capitalCanonicalScheduleExact : capitalCanonicalSchedule =
    producerCanonicalSchedule capitalPremises capitalReduction capitalOrdering
      capitalSorted capitalSupportTransport capitalAccounting
  capitalWithdrawnClassified :
    (generation : RegistrationGeneration name) ->
    Elem generation (endpointWithdrawnGenerations
      (accountedEndpoint capitalAccounting)) ->
    DeletedGenerationClassification name key world error value nameEq original
      generation

||| The public CP3 schedule is a projection of the exact producer chain, not a
||| constructor argument.  A coherent caller-selected `(tree,map)` pair has no
||| field through which it can enter this value.
public export
canonicalSchedule :
  IndependentCanonicalSchedule name key world error value protocol nameEq keyEq
    original ->
  CanonicalSchedule name key world error value protocol nameEq keyEq original
canonicalSchedule capital = capitalCanonicalSchedule capital

public export
0 originalTraceIndependent :
  (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq original) ->
  TraceIndependent name key world error value keyEq original
originalTraceIndependent capital =
  replayIndependent (chainReplayCapital (capitalPremises capital))

public export
0 canonicalReplayCorrespondence :
  (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq original) ->
  RelationalReplayCorrespondence name key world error value original
    (canonicalTrace (canonicalSchedule capital))
canonicalReplayCorrespondence
  (MkIndependentCanonicalSchedule premises reduction ordering sorted
    supportTransport accounting _ Refl classified) =
      composeRelationalReplayCorrespondence
        (reductionReplayCorrespondence reduction)
        (sortingReplayCorrespondence sorted)

public export
0 canonicalOccurrenceCorrespondence :
  (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq original) ->
  ActionRegistrationReplayCorrespondence name key world error value original
    (canonicalTrace (canonicalSchedule capital))
canonicalOccurrenceCorrespondence
  (MkIndependentCanonicalSchedule premises reduction ordering sorted
    supportTransport accounting _ Refl classified) =
      deletionSortingOccurrenceCorrespondence reduction sorted

public export
0 canonicalRegistrationAuthentication :
  (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq original) ->
  AuthenticatedCanonicalRegistrationMap name key world error value original
    (canonicalTrace (canonicalSchedule capital))
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)))
    (canonicalRegistrationTree (canonicalSchedule capital))
    (canonicalOccurrenceCorrespondence capital)
canonicalRegistrationAuthentication
  (MkIndependentCanonicalSchedule premises reduction ordering sorted
    supportTransport accounting _ Refl classified) =
      accountedRegistrationAuthentication accounting

public export
0 canonicalReplayPremises :
  (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq original) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq
    (canonicalTrace (canonicalSchedule capital))
canonicalReplayPremises
  (MkIndependentCanonicalSchedule premises reduction ordering sorted
    supportTransport accounting _ Refl classified) = sortedPremises sorted

public export
0 canonicalTraceIndependent :
  (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq original) ->
  TraceIndependent name key world error value keyEq
    (canonicalTrace (canonicalSchedule capital))
canonicalTraceIndependent
  (MkIndependentCanonicalSchedule premises reduction ordering sorted
    supportTransport accounting _ Refl classified) =
      replayIndependent (sortedPremises sorted)

public export
0 canonicalWithdrawnClassified :
  (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq original) ->
  (generation : RegistrationGeneration name) ->
  Elem generation (endpointWithdrawnGenerations
    (canonicalEndpoint (canonicalSchedule capital))) ->
  DeletedGenerationClassification name key world error value nameEq original
    generation
canonicalWithdrawnClassified
  (MkIndependentCanonicalSchedule premises reduction ordering sorted
    supportTransport accounting _ Refl classified) = classified

||| Complete simultaneous-package constructor.  It merely seals the exact
||| producer values; all consumer-facing maps and schedules are derived above.
public export
0 assembleIndependentCanonicalSchedule :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (premises : CanonicalizationPremises name key world error value protocol
    nameEq keyEq original) ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)) ->
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering) ->
  (supportTransport : CanonicalSupportTransport name key world error value
    nameEq keyEq originalFinal (reducedFinal reduction)
      (cumulativeEndpoint reduction) (orderedSupportNames ordering)) ->
  (accounting : OneTraceOrchestrationAccounting name key world error value
    protocol nameEq keyEq original reduction ordering sorted) ->
  ((generation : RegistrationGeneration name) ->
    Elem generation (endpointWithdrawnGenerations
      (accountedEndpoint accounting)) ->
    DeletedGenerationClassification name key world error value nameEq original
      generation) ->
  IndependentCanonicalSchedule name key world error value protocol nameEq keyEq
    original
assembleIndependentCanonicalSchedule nameEq keyEq protocol original premises
  reduction ordering sorted supportTransport accounting classified =
    MkIndependentCanonicalSchedule premises reduction ordering sorted
      supportTransport accounting
      (producerCanonicalSchedule premises reduction ordering sorted
        supportTransport accounting)
      Refl classified

||| The hard producer derives the typed cumulative classification from the
||| deletion history and returns the simultaneous package above.  Consumers no
||| longer receive an opaque schedule detached from replay indices.
public export
0 independentCanonicalScheduleSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  CanonicalizationPremises name key world error value protocol nameEq keyEq original ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq
    keyEq original) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal reduction)) ->
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq
    keyEq (reducedTrace reduction) ordering) ->
  CanonicalSupportTransport name key world error value nameEq keyEq originalFinal
    (reducedFinal reduction) (cumulativeEndpoint reduction)
      (orderedSupportNames ordering) ->
  OneTraceOrchestrationAccounting name key world error value protocol nameEq keyEq
    original reduction ordering sorted ->
  IndependentCanonicalSchedule name key world error value protocol nameEq keyEq
    original
independentCanonicalScheduleSpike nameEq keyEq protocol original premises
  reduction ordering sorted supportTransport accounting =
    assembleIndependentCanonicalSchedule nameEq keyEq protocol original premises
      reduction ordering sorted supportTransport accounting
      (canonicalAccountedGenerationClassified accounting)


||| Observe ownership ONCE before building a segment progress packet.
||| This is the same R175 fixed-order rank; unowned actions remain barriers.
public export
0 canonicalWorkActionRank :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (fixedOrder : List name) ->
  (action : Action name key value world error) -> Maybe Nat
canonicalWorkActionRank name key world error value nameEq fixedOrder action =
  case (the (Maybe name) (case action of
    OInsert child (ChildOf parent) component => Just parent
    LBegin actor => Just actor
    LAdvance actor => Just actor
    LDivert actor => Just actor
    LLeave actor => Just actor
    LUnload actor => Just actor
    _ => Nothing)) of
    Nothing => Nothing
    Just owner => Just (length (Data.List.takeWhile (\candidate => case decEq @{nameEq} candidate owner of
      Yes same => False
      No distinct => True) fixedOrder))

||| One action's exact R175 ownership-rank observation. External/unowned actions
||| introduce a barrier; their ordinal is never erased into an owned segment.
0 canonicalWorkRankStep :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (fixedOrder : List name) ->
  (action : Action name key value world error) ->
  (segments : List (List Nat)) -> List (List Nat)
canonicalWorkRankStep name key world error value nameEq fixedOrder action segments =
  rankSegmentStep (canonicalWorkActionRank name key world error value nameEq fixedOrder action) segments

||| The new action fold computes EXACTLY the existing R175 whole-trace measure
||| input, not a replacement word or a new per-actor debt.
0 canonicalWorkRankSegmentsFold :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (fixedOrder : List name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (canonicalWorkRankSegments name key world error value nameEq fixedOrder trace =
    traceActionFold name key world error value (List (List Nat))
      (canonicalWorkRankStep name key world error value nameEq fixedOrder) [[]] trace)
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder NoTransitions = Refl
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (OInsert child Root component) tag checked) rest) =
    cong ([] ::) (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest)
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (OInsert child (ChildOf parent) component) tag checked) rest) =
    rewrite sym (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest) in
      case (the (observed : List (List Nat) **
        canonicalWorkRankSegments name key world error value nameEq fixedOrder rest = observed)
        (canonicalWorkRankSegments name key world error value nameEq fixedOrder rest ** Refl)) of
          ([] ** exact) => rewrite exact in Refl
          ((segment :: later) ** exact) => rewrite exact in Refl
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (ORetire actor) tag checked) rest) =
    cong ([] ::) (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest)
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (ORemove actor) tag checked) rest) =
    cong ([] ::) (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest)
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (LBegin actor) tag checked) rest) =
    rewrite sym (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest) in
      case (the (observed : List (List Nat) **
        canonicalWorkRankSegments name key world error value nameEq fixedOrder rest = observed)
        (canonicalWorkRankSegments name key world error value nameEq fixedOrder rest ** Refl)) of
          ([] ** exact) => rewrite exact in Refl
          ((segment :: later) ** exact) => rewrite exact in Refl
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (LAdvance actor) tag checked) rest) =
    rewrite sym (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest) in
      case (the (observed : List (List Nat) **
        canonicalWorkRankSegments name key world error value nameEq fixedOrder rest = observed)
        (canonicalWorkRankSegments name key world error value nameEq fixedOrder rest ** Refl)) of
          ([] ** exact) => rewrite exact in Refl
          ((segment :: later) ** exact) => rewrite exact in Refl
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (LDivert actor) tag checked) rest) =
    rewrite sym (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest) in
      case (the (observed : List (List Nat) **
        canonicalWorkRankSegments name key world error value nameEq fixedOrder rest = observed)
        (canonicalWorkRankSegments name key world error value nameEq fixedOrder rest ** Refl)) of
          ([] ** exact) => rewrite exact in Refl
          ((segment :: later) ** exact) => rewrite exact in Refl
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (LLeave actor) tag checked) rest) =
    rewrite sym (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest) in
      case (the (observed : List (List Nat) **
        canonicalWorkRankSegments name key world error value nameEq fixedOrder rest = observed)
        (canonicalWorkRankSegments name key world error value nameEq fixedOrder rest ** Refl)) of
          ([] ** exact) => rewrite exact in Refl
          ((segment :: later) ** exact) => rewrite exact in Refl
canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq (LUnload actor) tag checked) rest) =
    rewrite sym (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder rest) in
      case (the (observed : List (List Nat) **
        canonicalWorkRankSegments name key world error value nameEq fixedOrder rest = observed)
        (canonicalWorkRankSegments name key world error value nameEq fixedOrder rest ** Refl)) of
          ([] ** exact) => rewrite exact in Refl
          ((segment :: later) ** exact) => rewrite exact in Refl

||| Fold the exact untouched prefix over an observed suffix. Barriers stay in
||| their actual positions because the fold still consumes every prefix action.
0 canonicalActionFoldAppend :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (observation : Type) ->
  (observe : Action name key value world error -> observation -> observation) ->
  (seed : observation) ->
  {initial, middle, finalState : SystemState name key value world error} ->
  (prefixTrace : Transitions initial middle) -> (suffix : Transitions middle finalState) ->
  (traceActionFold name key world error value observation observe seed (appendTransitions prefixTrace suffix) =
   traceActionFold name key world error value observation observe
     (traceActionFold name key world error value observation observe seed suffix) prefixTrace)
canonicalActionFoldAppend name key world error value observation observe seed NoTransitions suffix = Refl
canonicalActionFoldAppend name key world error value observation observe seed (MoreTransitions step rest) suffix =
  cong (observe (transitionAction step))
    (canonicalActionFoldAppend name key world error value observation observe seed rest suffix)

||| Authentic sealed replay preserves the EXACT R175 rank segments of its
||| suffix, including every external/unowned barrier and every owned rank.
0 canonicalWorkSealedSuffixRankSegments :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (fixedOrder : List name) ->
  {sourceFirst, sourceFinal, replayedFirst, replayedFinal : SystemState name key value world error} ->
  {source : Transitions sourceFirst sourceFinal} ->
  {replayed : Transitions replayedFirst replayedFinal} ->
  (SealedSuffixReplaySpine name key world error value nameEq keyEq source replayed) ->
  (canonicalWorkRankSegments name key world error value nameEq fixedOrder replayed =
   canonicalWorkRankSegments name key world error value nameEq fixedOrder source)
canonicalWorkSealedSuffixRankSegments name key world error value nameEq keyEq fixedOrder
  {source} {replayed} seal =
    trans (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder replayed)
      (trans (sealedSuffixActionFoldSame name key world error value nameEq keyEq (List (List Nat))
        (canonicalWorkRankStep name key world error value nameEq fixedOrder) [[]] seal)
        (sym (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder source)))

||| The ACTUAL checked result has the exact transposed rank observation under
||| the untouched actual prefix. No caller-selected suffix word is substituted.
0 canonicalWorkAdjacentTargetRankFold :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) -> (fixedOrder : List name) ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal originalFinal) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq
    original prefixTrace left right suffix diamond) ->
  (canonicalWorkRankSegments name key world error value nameEq fixedOrder (swappedTrace result) =
   traceActionFold name key world error value (List (List Nat))
    (canonicalWorkRankStep name key world error value nameEq fixedOrder)
    (canonicalWorkRankStep name key world error value nameEq fixedOrder (transitionAction right)
      (canonicalWorkRankStep name key world error value nameEq fixedOrder (transitionAction left)
        (canonicalWorkRankSegments name key world error value nameEq fixedOrder suffix))) prefixTrace)
canonicalWorkAdjacentTargetRankFold name key world error value nameEq keyEq protocol fixedOrder
  original prefixTrace left right suffix diamond result =
    trans (cong (canonicalWorkRankSegments name key world error value nameEq fixedOrder)
      (swappedDecomposition result))
      (trans (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder
        (appendTransitions prefixTrace (MoreTransitions (movedRight diamond)
          (MoreTransitions (movedLeft diamond) (replayedSuffix result)))))
        (trans (canonicalActionFoldAppend name key world error value (List (List Nat))
          (canonicalWorkRankStep name key world error value nameEq fixedOrder) [[]] prefixTrace
          (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result))))
          (rewrite movedRightAction diamond in
           rewrite movedLeftAction diamond in
             cong (\segments => traceActionFold name key world error value (List (List Nat))
               (canonicalWorkRankStep name key world error value nameEq fixedOrder)
               (canonicalWorkRankStep name key world error value nameEq fixedOrder (transitionAction right)
                 (canonicalWorkRankStep name key world error value nameEq fixedOrder (transitionAction left) segments)) prefixTrace)
               (trans (sealedSuffixActionFoldSame name key world error value nameEq keyEq (List (List Nat))
                 (canonicalWorkRankStep name key world error value nameEq fixedOrder) [[]] (sealedSuffixReplay result))
                 (sym (canonicalWorkRankSegmentsFold name key world error value nameEq fixedOrder suffix))))))

||| Reinspection measures the SAME actual sealed target under the SAME fixed
||| support order. This is the whole worklist measure, not a selected actor's
||| resettable debt. Strict decrease still needs an operational descending choice.
0 canonicalWorkAcceptedResultInversionMeasure :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (shape : ClosingFreeTraceShape name key world error value nameEq keyEq original) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (current : CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering) ->
  {pairFirst, pairMiddle, pairFinal : SystemState name key value world error} ->
  (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal (sortingCurrentFinal (workReachedReplay current))) ->
  (orientation : AdjacentSwapOrientationEvidence left right) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq
    (sortingCurrentTrace (workReachedReplay current)) prefixTrace left right suffix diamond) ->
  (canonicalWorkGlobalInversionMeasure name key world error value protocol nameEq keyEq ordering
    (canonicalWorkAcceptAdjacentResult name key world error value nameEq keyEq protocol
      original premises shape ordering unique current prefixTrace left right suffix orientation diamond result) =
   foldr (+) Z (map DGamma.CP5ConfluenceWorkMeasureSpike.rankInversions (traceActionFold name key world error value (List (List Nat))
    (canonicalWorkRankStep name key world error value nameEq (orderedSupportNames ordering))
    (canonicalWorkRankStep name key world error value nameEq (orderedSupportNames ordering) (transitionAction right)
      (canonicalWorkRankStep name key world error value nameEq (orderedSupportNames ordering) (transitionAction left)
        (canonicalWorkRankSegments name key world error value nameEq (orderedSupportNames ordering) suffix))) prefixTrace)))
canonicalWorkAcceptedResultInversionMeasure name key world error value nameEq keyEq protocol
  original premises shape ordering unique current prefixTrace left right suffix orientation diamond result =
    cong (\segments => foldr (+) Z (map DGamma.CP5ConfluenceWorkMeasureSpike.rankInversions segments))
      (canonicalWorkAdjacentTargetRankFold name key world error value nameEq keyEq protocol
        (orderedSupportNames ordering) (sortingCurrentTrace (workReachedReplay current))
        prefixTrace left right suffix diamond result)

||| Eliminate only an equation to an EXPLICIT observed value. The action is not
||| reopened while transporting the opaque packet's target/decrease fields.
0 canonicalWorkObservedActionLift :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (fixedOrder : List name) ->
  (action : Action name key value world error) -> (observed : Maybe Nat) ->
  (canonicalWorkActionRank name key world error value nameEq fixedOrder action = observed) ->
  {source, target : List (List Nat)} -> (SegmentedRankProgress source target) ->
  (SegmentedRankProgress
    (canonicalWorkRankStep name key world error value nameEq fixedOrder action source)
    (rankSegmentStep observed target))
canonicalWorkObservedActionLift name key world error value nameEq fixedOrder action observed exact progress =
  replace {p = \chosen => SegmentedRankProgress (rankSegmentStep chosen source) (rankSegmentStep observed target)}
    (sym exact) (rankSegmentObservedStepProgress observed progress)

||| Lift the actual untouched action sequence and its decrease simultaneously.
||| The fixed order cannot reset during recursion; barriers are retained.
0 canonicalWorkObservedSequenceLift :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (fixedOrder : List name) ->
  {first, finalState : SystemState name key value world error} ->
  (earlier : Transitions first finalState) ->
  (source, target : List (List Nat)) -> (SegmentedRankProgress source target) ->
  (SegmentedRankProgress
    (traceActionFold name key world error value (List (List Nat))
      (canonicalWorkRankStep name key world error value nameEq fixedOrder) source earlier)
    (traceActionFold name key world error value (List (List Nat))
      (canonicalWorkRankStep name key world error value nameEq fixedOrder) target earlier))
canonicalWorkObservedSequenceLift name key world error value nameEq fixedOrder NoTransitions source target progress = progress
canonicalWorkObservedSequenceLift name key world error value nameEq fixedOrder
  (MoreTransitions (Fired stepNameEq stepKeyEq action tag checked) rest) source target progress =
    canonicalWorkObservedActionLift name key world error value nameEq fixedOrder action
      (canonicalWorkActionRank name key world error value nameEq fixedOrder action) Refl
      (canonicalWorkObservedSequenceLift name key world error value nameEq fixedOrder rest source target progress)

||| Exact whole-prefix decrease at the SAME two observed action ranks.
||| No unproved rank decrease or arbitrary target word is accepted as a premise.
0 canonicalWorkObservedPairDrop :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (fixedOrder : List name) ->
  {first, pairFirst : SystemState name key value world error} ->
  (earlier : Transitions first pairFirst) ->
  (leftAction, rightAction : Action name key value world error) ->
  (leftRank, rightRank : Nat) ->
  (canonicalWorkActionRank name key world error value nameEq fixedOrder leftAction = Just leftRank) ->
  (canonicalWorkActionRank name key world error value nameEq fixedOrder rightAction = Just rightRank) ->
  (rankCrossing leftRank rightRank = 1) -> (segments : List (List Nat)) ->
  (foldr (+) Z (map DGamma.CP5ConfluenceWorkMeasureSpike.rankInversions
    (traceActionFold name key world error value (List (List Nat))
      (canonicalWorkRankStep name key world error value nameEq fixedOrder)
      (canonicalWorkRankStep name key world error value nameEq fixedOrder leftAction
        (canonicalWorkRankStep name key world error value nameEq fixedOrder rightAction segments)) earlier)) =
   S (foldr (+) Z (map DGamma.CP5ConfluenceWorkMeasureSpike.rankInversions
    (traceActionFold name key world error value (List (List Nat))
      (canonicalWorkRankStep name key world error value nameEq fixedOrder)
      (canonicalWorkRankStep name key world error value nameEq fixedOrder rightAction
        (canonicalWorkRankStep name key world error value nameEq fixedOrder leftAction segments)) earlier))))
canonicalWorkObservedPairDrop name key world error value nameEq fixedOrder earlier
  leftAction rightAction leftRank rightRank leftExact rightExact crossed segments =
    rewrite leftExact in rewrite rightExact in
      segmentedRankProgressDrops (canonicalWorkObservedSequenceLift name key world error value nameEq fixedOrder earlier
        (rankSegmentStep (Just leftRank) (rankSegmentStep (Just rightRank) segments))
        (rankSegmentStep (Just rightRank) (rankSegmentStep (Just leftRank) segments))
        (rankSegmentHeadProgress leftRank rightRank segments crossed))

||| The accepted operational swap decreases the actual worklist by exactly one.
||| Orientation and both observed ranks refer to the actual checked pair in the
||| same sealed result. Discovering an applicable descending pair remains open.
0 canonicalWorkAcceptedObservedPairDrops :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (shape : ClosingFreeTraceShape name key world error value nameEq keyEq original) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq originalFinal) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (current : CanonicalSortingWorklist name key world error value protocol nameEq keyEq original ordering) ->
  {pairFirst, pairMiddle, pairFinal : SystemState name key value world error} ->
  (prefixTrace : Transitions initial pairFirst) ->
  (left : Transition pairFirst pairMiddle) -> (right : Transition pairMiddle pairFinal) ->
  (suffix : Transitions pairFinal (sortingCurrentFinal (workReachedReplay current))) ->
  (orientation : AdjacentSwapOrientationEvidence left right) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq
    (sortingCurrentTrace (workReachedReplay current)) prefixTrace left right suffix diamond) ->
  (leftRank, rightRank : Nat) ->
  (canonicalWorkActionRank name key world error value nameEq (orderedSupportNames ordering) (transitionAction left) = Just leftRank) ->
  (canonicalWorkActionRank name key world error value nameEq (orderedSupportNames ordering) (transitionAction right) = Just rightRank) ->
  (rankCrossing leftRank rightRank = 1) ->
  (canonicalWorkGlobalInversionMeasure name key world error value protocol nameEq keyEq ordering current =
    S (canonicalWorkGlobalInversionMeasure name key world error value protocol nameEq keyEq ordering
      (canonicalWorkAcceptAdjacentResult name key world error value nameEq keyEq protocol
        original premises shape ordering unique current prefixTrace left right suffix orientation diamond result)))
canonicalWorkAcceptedObservedPairDrops name key world error value nameEq keyEq protocol
  original premises shape ordering unique current prefixTrace left right suffix orientation diamond result
  leftRank rightRank leftExact rightExact crossed =
    trans (cong (\segments => foldr (+) Z (map DGamma.CP5ConfluenceWorkMeasureSpike.rankInversions segments))
      (trans (cong (canonicalWorkRankSegments name key world error value nameEq (orderedSupportNames ordering))
        (sym (originalDecomposition result)))
        (trans (canonicalWorkRankSegmentsFold name key world error value nameEq (orderedSupportNames ordering)
          (appendTransitions prefixTrace (MoreTransitions left (MoreTransitions right suffix))))
          (trans (canonicalActionFoldAppend name key world error value (List (List Nat))
            (canonicalWorkRankStep name key world error value nameEq (orderedSupportNames ordering)) [[]] prefixTrace
            (MoreTransitions left (MoreTransitions right suffix)))
            (cong (\segments => traceActionFold name key world error value (List (List Nat))
              (canonicalWorkRankStep name key world error value nameEq (orderedSupportNames ordering))
              (canonicalWorkRankStep name key world error value nameEq (orderedSupportNames ordering) (transitionAction left)
                (canonicalWorkRankStep name key world error value nameEq (orderedSupportNames ordering) (transitionAction right) segments)) prefixTrace)
              (sym (canonicalWorkRankSegmentsFold name key world error value nameEq (orderedSupportNames ordering) suffix)))))))
      (trans (canonicalWorkObservedPairDrop name key world error value nameEq (orderedSupportNames ordering) prefixTrace
        (transitionAction left) (transitionAction right) leftRank rightRank leftExact rightExact crossed
        (canonicalWorkRankSegments name key world error value nameEq (orderedSupportNames ordering) suffix))
        (sym (cong S (canonicalWorkAcceptedResultInversionMeasure name key world error value nameEq keyEq protocol
          original premises shape ordering unique current prefixTrace left right suffix orientation diamond result))))
