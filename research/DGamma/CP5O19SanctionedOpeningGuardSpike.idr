module DGamma.CP5O19SanctionedOpeningGuardSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4TerminalRecovery
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5O20BlockResolverFrameSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native location, including its nonempty edge, gives a strict bound in
||| the exact containing trace. No word search or global index oracle.
export
0 o19LocatedOrdinalBound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {action : Action name key value world error} ->
  (location : LocatedActionOccurrence action trace) -> LT (locatedActionOrdinal location) (transitionCount trace)
o19LocatedOrdinalBound (MkLocatedActionOccurrence before afterState prefixTrace step tail exact split) =
  rewrite sym split in
    rewrite o19TransitionCountAppend prefixTrace (MoreTransitions step tail) in
      replace {p = LTE (S (transitionCount prefixTrace))}
        (plusSuccRightSucc (transitionCount prefixTrace) (transitionCount tail))
        (LTESucc (lteAddRight (transitionCount prefixTrace)))

||| A present name has a birth strictly within the already-executed prefix.
||| Any birth in the actual suffix would have a different original ordinal,
||| contradicting global raw-name insertion uniqueness. No state persistence
||| hypothesis is taken here (removal is still possible).
export
0 o19PresentExcludesLaterBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, cut, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> (earlier : Transitions initial cut) -> (later : Transitions cut finalState) ->
  appendTransitions earlier later = whole ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq whole ->
  UniqueRawNameInsertions name key world error value nameEq keyEq whole ->
  (selected : name) -> (fiber : Fiber name key value world error) -> lookupFiber @{nameEq} selected (registry cut) = Just fiber ->
  (parent : Parent name) -> (component : Component key value world error) ->
  LocatedActionOccurrence (OInsert selected parent component) later -> Void
o19PresentExcludesLaterBirth {name} {key} {world} {error} {value} nameEq keyEq protocol whole earlier later exact bundle unique selected fiber found
  parent component (MkLocatedActionOccurrence laterBefore laterAfter laterPrefix laterStep laterTail laterAction laterSplit) =
    exclude (rawMetadataBirthAtPrefix name key world error value nameEq keyEq earlier earlier NoTransitions
      (currentBirthTraceAppendEmpty name key world error value earlier)
      (fst (alignedAppendSplit earlier later (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym exact) (replayAligned bundle))))
      (replayInitialEmpty bundle) selected fiber found)
  where
    0 exclude : LocatedActionOccurrence (OInsert selected (fiberParent fiber) (fiberComponent fiber)) earlier -> Void
    exclude birth@(MkLocatedActionOccurrence before afterState earlyPrefix earlyStep earlyTail earlyAction earlySplit) =
      succNotLTEpred (transitive (o19LocatedOrdinalBound birth)
        (replace {p = LTE (transitionCount earlier)}
          (sym (trans (uniqueInsertionPosition unique selected (fiberParent fiber) parent (fiberComponent fiber) component
            (MkLocatedActionOccurrence before afterState earlyPrefix earlyStep (appendTransitions earlyTail later) earlyAction
              (trans (sym (appendTransitionsAssociative earlyPrefix (MoreTransitions earlyStep earlyTail) later))
                (trans (cong (\segment => appendTransitions segment later) earlySplit) exact)))
            (MkLocatedActionOccurrence laterBefore laterAfter (appendTransitions earlier laterPrefix) laterStep laterTail laterAction
              (trans (appendTransitionsAssociative earlier laterPrefix (MoreTransitions laterStep laterTail))
                (trans (cong (appendTransitions earlier) laterSplit) exact))))
            (o19TransitionCountAppend earlier laterPrefix))) (lteAddRight (transitionCount earlier))))

||| Locate a supplied physical occurrence in its own suffix. The recursive
||| prefix is the real list of earlier transitions, not an ordinal chosen
||| by the caller or a search by action label.
export
0 o19LocateNativeOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (trace : Transitions first last) -> (step : Transition before afterState) -> OccursIn step trace ->
  (action : Action name key value world error) -> transitionAction step = action -> LocatedActionOccurrence action trace
o19LocateNativeOccurrence (MoreTransitions _ tail) step OccursHere action labelled =
  MkLocatedActionOccurrence _ _ NoTransitions step tail labelled Refl
o19LocateNativeOccurrence (MoreTransitions head tail) step (OccursLater there) action labelled =
  case o19LocateNativeOccurrence tail step there action labelled of
    MkLocatedActionOccurrence chosenBefore chosenAfter earlier found later exact split =>
      MkLocatedActionOccurrence chosenBefore chosenAfter (MoreTransitions head earlier) found later exact (cong (MoreTransitions head) split)

||| Only for a swap ALREADY sanctioned. The pre-left checked Begin supplies
||| a clean, present (not yet installed) right fiber. On this same original
||| trace there is no later insertion of its name, root or child.
export
0 o19SanctionedRightNoLaterBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState : SystemState name key value world error} -> (source : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (later : Transitions (blockPreStart (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) finalState) ->
  appendTransitions (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) later = source ->
  (parent : Parent name) -> (component : Component key value world error) ->
  LocatedActionOccurrence (OInsert (actorRight swap) parent component) later -> Void
o19SanctionedRightNoLaterBirth nameEq keyEq protocol swap source blocks bundle safety unique later exact parent component birth =
  case o20ObserveActualBegin nameEq keyEq (actorRight swap)
    (blockPreStart (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (earlyApplicationFinal (safetyRightOpeningEarly safety)) (MkBeginStep (earlyApplicationChecked (safetyRightOpeningEarly safety))) of
      MkO20BeginObservation owner origin table view found resolved afterShape =>
        o19PresentExcludesLaterBirth nameEq keyEq protocol source
          (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) later exact bundle unique (actorRight swap)
          (MkFiber owner origin False table (Inactive Nothing)) found parent component birth

||| Backwards clean-fiber frame for a REAL local update. Without a birth of
||| the selected name, replacement cannot unretire it and deletion cannot
||| create a later clean lookup. Foreign updates preserve the entire fiber.
export
0 o19CleanBeforeLocalUpdate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected, actor : name) ->
  (source, target : Registry name key value world error) ->
  RegistryLocalUpdate name key world error value nameEq actor source target ->
  ((selected = actor) -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source = Nothing -> Void) ->
  (observed : Fiber name key value world error) -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected target = Just observed -> retired observed = False ->
  (previous : Fiber name key value world error ** (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected source = Just previous, retired previous = False))
o19CleanBeforeLocalUpdate nameEq selected actor source target update noBirth observed found clean =
  case decEq @{nameEq} selected actor of
    No foreign => (observed ** (trans (sym (registryLocalUpdateForeign nameEq selected actor foreign source update)) found, clean))
    Yes same => sameOwner same target update (trans (cong (\query => lookupFiber {name} {key} {value} {world} {error} @{nameEq} query target) (sym same)) found)
  where
    0 sameOwner : selected = actor -> (actualTarget : Registry name key value world error) -> RegistryLocalUpdate name key world error value nameEq actor source actualTarget ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor actualTarget = Just observed ->
      (previous : Fiber name key value world error ** (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected source = Just previous, retired previous = False))
    sameOwner same _ (LocalInsert fiber absent) _ = void (noBirth same absent)
    sameOwner same _ (LocalDelete {oldFiber}) atTarget =
      void (nothingIsNotJust (trans (sym (DGamma.CP4DeletionSelectedOwn.lookupDeleteSelf @{nameEq} actor source)) atTarget))
    sameOwner same _ (LocalReplace fiber {oldFiber} {oldFound} {retirementUpdate = RetirementStable stable}) atTarget =
      (oldFiber ** (trans (cong (\query => lookupFiber {name} {key} {value} {world} {error} @{nameEq} query source) same) oldFound,
        trans (sym stable) (trans (cong retired (justInjective (trans (sym (lookupReplacedFiber @{nameEq} actor oldFiber fiber source oldFound)) atTarget))) clean)))
    sameOwner same _ (LocalReplace fiber {oldFiber} {oldFound} {retirementUpdate = RetirementApplied applied}) atTarget =
      void (uninhabited (trans (sym applied) (trans (cong retired (justInjective (trans (sym (lookupReplacedFiber @{nameEq} actor oldFiber fiber source oldFound)) atTarget))) clean)))

||| Structural backward propagation of the actual later opening fiber's
||| clean bit. The only prohibited edge is a native reinsertion of the name.
export
0 o19CleanBeforeNoBirthSpine :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> AlignedTransitions name key world error value nameEq keyEq trace ->
  ({before, afterState : SystemState name key value world error} ->
    (step : Transition before afterState) -> OccursIn step trace -> (parent : Parent name) ->
    (component : Component key value world error) -> Not (transitionAction step = OInsert selected parent component)) ->
  (fiber : Fiber name key value world error) -> lookupFiber @{nameEq} selected (registry last) = Just fiber -> retired fiber = False ->
  (previous : Fiber name key value world error ** (lookupFiber @{nameEq} selected (registry first) = Just previous, retired previous = False))
o19CleanBeforeNoBirthSpine nameEq keyEq selected _ AlignedEnd noBirth fiber found clean = (fiber ** (found, clean))
o19CleanBeforeNoBirthSpine {name} {key} {world} {error} {value} {first} nameEq keyEq selected _
  (AlignedStep {middle} action tag checked rest tail) noBirth fiber found clean =
    case o19CleanBeforeNoBirthSpine nameEq keyEq selected rest tail (\step, there => noBirth step (OccursLater there)) fiber found clean of
      (next ** (nextFound, nextClean)) =>
        o19CleanBeforeLocalUpdate nameEq selected (actionOwner action) (registry first) (registry middle)
          (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action first middle tag
            (checkedActionProjects nameEq keyEq action first middle tag checked)))
          (\same, absent => case rawAbsentOwnerInsertion name key world error value nameEq keyEq action first middle tag
            (checkedActionProjects nameEq keyEq action first middle tag checked) absent of
              (parent ** (component ** exact)) => noBirth (Fired nameEq keyEq action tag checked) OccursHere parent component
                (trans exact (cong (\owner => OInsert owner parent component) (sym same))))
          next nextFound nextClean

||| Native Retire and Remove cannot produce a clean present lookup of the
||| same actor immediately after the edge.
export
0 o19CleanTargetExcludesControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, middle, last : SystemState name key value world error} ->
  (step : Transition first middle) -> (tail : Transitions middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step tail) ->
  (fiber : Fiber name key value world error) -> lookupFiber @{nameEq} selected (registry middle) = Just fiber -> retired fiber = False ->
  (Not (transitionAction step = ORetire selected), Not (transitionAction step = ORemove selected))
o19CleanTargetExcludesControl {first = MkSystemState ambient source} {middle} nameEq keyEq selected _ _
  (AlignedStep action tag checked _ aligned) fiber found clean =
    (\exact => case exact of
      Refl => case retireSuccessView nameEq keyEq selected ambient source tag middle
        (checkedActionProjects nameEq keyEq (ORetire selected) (MkSystemState ambient source) middle tag checked) of
          MkRetireSuccessView old@(MkFiber _ _ _ _ _) oldFound =>
            uninhabited (trans (cong retired (justInjective (trans (sym (lookupReplacedFiber @{nameEq} selected old (retireFiber old) source oldFound)) found))) clean),
     \exact => case exact of
      Refl => case removeSuccessView nameEq keyEq selected ambient source tag middle
        (checkedActionProjects nameEq keyEq (ORemove selected) (MkSystemState ambient source) middle tag checked) of
          MkRemoveSuccessView old oldFound removable noChild =>
            nothingIsNotJust (trans (sym (DGamma.CP4DeletionSelectedOwn.lookupDeleteSelf @{nameEq} selected source)) found))

||| Native Retire and Remove are excluded at each physical occurrence of a
||| no-rebirth spine whose endpoint is clean. The clean observation after
||| the chosen edge is produced from its own actual remaining suffix.
export
0 o19CleanSpineExcludesControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (trace : Transitions first last) -> AlignedTransitions name key world error value nameEq keyEq trace ->
  ({edgeBefore, edgeAfter : SystemState name key value world error} ->
    (step : Transition edgeBefore edgeAfter) -> OccursIn step trace -> (parent : Parent name) ->
    (component : Component key value world error) -> Not (transitionAction step = OInsert selected parent component)) ->
  (fiber : Fiber name key value world error) -> lookupFiber @{nameEq} selected (registry last) = Just fiber -> retired fiber = False ->
  (chosen : Transition before afterState) -> OccursIn chosen trace ->
  (Not (transitionAction chosen = ORetire selected), Not (transitionAction chosen = ORemove selected))
o19CleanSpineExcludesControl nameEq keyEq selected _ aligned@(AlignedStep action tag checked rest tail) noBirth fiber found clean _ OccursHere =
  case o19CleanBeforeNoBirthSpine nameEq keyEq selected rest tail (\step, there => noBirth step (OccursLater there)) fiber found clean of
    (next ** (nextFound, nextClean)) =>
      o19CleanTargetExcludesControl nameEq keyEq selected (Fired nameEq keyEq action tag checked) rest aligned next nextFound nextClean
o19CleanSpineExcludesControl nameEq keyEq selected _ (AlignedStep action tag checked rest tail) noBirth fiber found clean chosen (OccursLater there) =
  o19CleanSpineExcludesControl nameEq keyEq selected rest tail (\step, occurs => noBirth step (OccursLater occurs)) fiber found clean chosen there

||| Two genuinely checked possible openings of the same name delimit a
||| physical window in an initially empty, unique-birth trace. They rule
||| out all three offending controls IN the window, without assuming the
||| later clean lookup is preserved from the earlier one.
export
0 o19OpeningWindowOwnerExclusion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, last, finalState, earlyOut, lateOut : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (window : Transitions first last) -> (later : Transitions last finalState) ->
  appendTransitions earlier (appendTransitions window later) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (selected : name) -> BeginStep nameEq keyEq selected first earlyOut -> BeginStep nameEq keyEq selected last lateOut ->
  O20AttachedRightOwnerExclusion name key world error value selected window
o19OpeningWindowOwnerExclusion {name} {key} {world} {error} {value} {first} {last} {earlyOut} {lateOut}
  nameEq keyEq protocol source earlier window later exact bundle unique selected early opening =
    case o20ObserveActualBegin nameEq keyEq selected first earlyOut early of
      MkO20BeginObservation component parent table view found resolved afterShape =>
        useEarly (MkFiber component parent False table (Inactive Nothing)) found
  where
    0 useEarly : (earlierFiber : Fiber name key value world error) ->
      lookupFiber @{nameEq} selected (registry first) = Just earlierFiber -> O20AttachedRightOwnerExclusion name key world error value selected window
    useEarly earlierFiber earlyFound =
      case o20ObserveActualBegin nameEq keyEq selected last lateOut opening of
        MkO20BeginObservation component parent table view found resolved afterShape =>
          useBoth (MkFiber component parent False table (Inactive Nothing)) found Refl
      where
        0 noBirth : {before, afterState : SystemState name key value world error} ->
          (step : Transition before afterState) -> OccursIn step window -> (parent : Parent name) ->
          (component : Component key value world error) -> Not (transitionAction step = OInsert selected parent component)
        noBirth step there parent component labelled =
          o19PresentExcludesLaterBirth nameEq keyEq protocol source earlier (appendTransitions window later) exact bundle unique selected earlierFiber earlyFound parent component
            (o19LocateNativeOccurrence (appendTransitions window later) step (appendLeftOccurrenceEmbedding window later step there)
              (OInsert selected parent component) labelled)
        0 controlExcluded : (endFiber : Fiber name key value world error) ->
          lookupFiber @{nameEq} selected (registry last) = Just endFiber -> retired endFiber = False ->
          {before, afterState : SystemState name key value world error} ->
          (step : Transition before afterState) -> OccursIn step window ->
          (Not (transitionAction step = ORetire selected), Not (transitionAction step = ORemove selected))
        controlExcluded endFiber lateFound clean step there =
          o19CleanSpineExcludesControl nameEq keyEq selected window
            (fst (alignedAppendSplit window later (snd (alignedAppendSplit earlier (appendTransitions window later)
              (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym exact) (replayAligned bundle))))))
            noBirth endFiber lateFound clean step there
        0 useBoth : (endFiber : Fiber name key value world error) ->
          lookupFiber @{nameEq} selected (registry last) = Just endFiber -> retired endFiber = False -> O20AttachedRightOwnerExclusion name key world error value selected window
        useBoth endFiber lateFound clean = MkO20AttachedRightOwnerExclusion
          (\step, there, component => noBirth step there Root component)
          (\step, there => fst (controlExcluded endFiber lateFound clean step there))
          (\step, there => snd (controlExcluded endFiber lateFound clean step there))

||| Derive R208b's named exclusion on the ACTUAL original left body of an
||| ALREADY sanctioned swap. This must not be used to construct the selector's
||| own `safetyRightOpeningEarly` or claimed on an arbitrary reached cursor.
export
0 o19SanctionedLeftOwnerExclusion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState : SystemState name key value world error} -> (source : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  O20AttachedRightOwnerExclusion name key world error value (actorRight swap)
    (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
o19SanctionedLeftOwnerExclusion nameEq keyEq protocol swap source blocks bundle safety unique =
  select (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety)
    (MkBeginStep (earlyApplicationChecked (safetyRightOpeningEarly safety)))
  where
    0 select :
      (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source) ->
      (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source) ->
      (order : BlockBefore name key world error value nameEq keyEq source (actorLeft swap) (actorRight swap) left right) ->
      {earlyOut : SystemState name key value world error} -> BeginStep nameEq keyEq (actorRight swap) (blockPreStart left) earlyOut ->
      O20AttachedRightOwnerExclusion name key world error value (actorRight swap) (blockBody left)
    select left right order early =
      restrict (o19OpeningWindowOwnerExclusion nameEq keyEq protocol source (traceBeforeBlock left)
        (appendTransitions (actorBlockTrace left) (betweenBlocks order))
        (appendTransitions (actorBlockTrace right) (traceAfterBlock right))
        (trans (cong (appendTransitions (traceBeforeBlock left)) (appendTransitionsAssociative (actorBlockTrace left) (betweenBlocks order)
          (appendTransitions (actorBlockTrace right) (traceAfterBlock right)))) (o19ActualBlockSpines left right order))
        bundle unique (actorRight swap) early (blockOpening right))
      where
        0 restrict : O20AttachedRightOwnerExclusion name key world error value (actorRight swap)
          (appendTransitions (actorBlockTrace left) (betweenBlocks order)) ->
          O20AttachedRightOwnerExclusion name key world error value (actorRight swap) (blockBody left)
        restrict excluded = MkO20AttachedRightOwnerExclusion
          (\step, there, component => excludesRightRootInsert excluded step (appendLeftOccurrenceEmbedding (actorBlockTrace left) (betweenBlocks order) step (OccursLater there)) component)
          (\step, there => excludesRightRetire excluded step (appendLeftOccurrenceEmbedding (actorBlockTrace left) (betweenBlocks order) step (OccursLater there)))
          (\step, there => excludesRightRemove excluded step (appendLeftOccurrenceEmbedding (actorBlockTrace left) (betweenBlocks order) step (OccursLater there)))

||| Transport the ORIGINAL exclusion via the sealed action origin of the
||| exact reached occurrence. Membership refers to the original selected
||| left body. No assertion about persistence of either lookup is used.
export
0 o19SanctionedControlNotRightOwnerAtOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState : SystemState name key value world error} -> (source : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {action : Action name key value world error} -> (occurrence : LocatedActionOccurrence action (cursorTrace current)) ->
  OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation current)) occurrence))
    (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  {controlled : name} -> O19LocalControl controlled action -> Not (controlled = actorRight swap)
o19SanctionedControlNotRightOwnerAtOrigin nameEq keyEq protocol swap source blocks bundle safety unique current occurrence there LocalRetire same =
  excludesRightRetire (o19SanctionedLeftOwnerExclusion nameEq keyEq protocol swap source blocks bundle safety unique)
    (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation current)) occurrence)) there
    (trans (locatedAction (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation current)) occurrence)) (cong ORetire same))
o19SanctionedControlNotRightOwnerAtOrigin nameEq keyEq protocol swap source blocks bundle safety unique current occurrence there LocalRemove same =
  excludesRightRemove (o19SanctionedLeftOwnerExclusion nameEq keyEq protocol swap source blocks bundle safety unique)
    (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation current)) occurrence)) there
    (trans (locatedAction (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation current)) occurrence)) (cong ORemove same))

||| Replay the selected control/activation orientation on the SAME reached
||| cursor, without a separate owner-exclusion or early-guard premise. The
||| reached left edge's literal origin must belong to the selected left body;
||| the reached right paper activation must have the selected right owner.
export
0 o19SanctionedControlActivationAtOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState, first, middle, last : SystemState name key value world error} -> (source : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (earlier : Transitions initial first) -> (left : Transition first middle) -> (right : Transition middle last) ->
  (later : Transitions last (cursorFinal current)) ->
  (exact : appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = cursorTrace current) ->
  OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation current))
    (locatedFirstAfterPrefix (cursorTrace current) earlier left (MoreTransitions right later) exact)))
    (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  {controlled : name} -> (action : Action name key value world error) -> O19LocalControl controlled action ->
  (labelled : transitionAction left = action) -> PaperActivationStep right -> transitionActor right = actorRight swap ->
  (fiber : Fiber name key value world error **
    (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
      (AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace current) earlier left right later diamond,
       lookupFiber @{nameEq} controlled (registry first) = Just fiber,
       lookupFiber @{nameEq} controlled (registry (swappedMiddle diamond)) = Just fiber)))
o19SanctionedControlActivationAtOrigin nameEq keyEq protocol swap source blocks bundle safety unique current earlier left right later exact there
  action control labelled activation owned =
    o19ControlActivationReplay nameEq keyEq protocol (cursorTrace current) earlier left right later exact (cursorBundle current)
      control labelled activation
      (\same => o19SanctionedControlNotRightOwnerAtOrigin nameEq keyEq protocol swap source blocks bundle safety unique current
        (locatedFirstAfterPrefix (cursorTrace current) earlier left (MoreTransitions right later) exact) there
        (replace {p = O19LocalControl controlled} (sym labelled) control) (trans same owned))

||| A real core-only left block supplies the named one-external-block
||| premise for these full selected traces (including their openings).
||| This does NOT supply R208b's expanded WholeBlock/Reached packages.
export
0 o19SanctionedCoreLeftOneExternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  ActorLifecycleCore nameEq (actorLeft swap) (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19AtMostOneExternalBlock nameEq
    (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
o19SanctionedCoreLeftOneExternal nameEq swap safety core =
  Left (NoRootOrchestrationStep (beginTransition (blockOpening (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (o19ActivationInternal nameEq (beginTransition (blockOpening (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) (PaperBeginStep Refl Refl))
    (o19ExpandedCoreNoRoot core))

||| Opposite-side birth guard. The original left actor was present at its
||| own checked opening. A name with an ACTUAL birth in the selected right
||| body, even a forced root, cannot be that left actor. Mere prior-root list
||| membership is not taken as a physical original birth.
export
0 o19SanctionedRightBirthDistinctFromLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState, birthBefore, birthAfter : SystemState name key value world error} -> (source : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (birth : Transition birthBefore birthAfter) ->
  OccursIn birth (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (controlled : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  transitionAction birth = OInsert controlled parent component -> Not (controlled = actorLeft swap)
o19SanctionedRightBirthDistinctFromLeft nameEq keyEq protocol swap source blocks bundle safety unique birth there controlled parent component labelled same =
  exclude (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (safetyBlocksOrdered safety) there
  where
    0 exclude :
      (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source) ->
      (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source) ->
      (order : BlockBefore name key world error value nameEq keyEq source (actorLeft swap) (actorRight swap) left right) ->
      OccursIn birth (blockBody right) -> Void
    exclude left right order member =
      frame (appendTransitions (actorBlockTrace left) (betweenBlocks order))
        (appendTransitions (actorBlockTrace right) (traceAfterBlock right))
        (trans (cong (appendTransitions (traceBeforeBlock left)) (appendTransitionsAssociative (actorBlockTrace left) (betweenBlocks order)
          (appendTransitions (actorBlockTrace right) (traceAfterBlock right)))) (o19ActualBlockSpines left right order))
        (appendLeftOccurrenceEmbedding (actorBlockTrace right) (traceAfterBlock right) birth (OccursLater member))
      where
        0 frame : (window : Transitions (blockPreStart left) (blockPreStart right)) ->
          (suffix : Transitions (blockPreStart right) finalState) ->
          appendTransitions (traceBeforeBlock left) (appendTransitions window suffix) = source -> OccursIn birth suffix -> Void
        frame window suffix exact inSuffix =
          case o20ObserveActualBegin nameEq keyEq (actorLeft swap) (blockPreStart left) (blockStart left) (blockOpening left) of
            MkO20BeginObservation own birthParent table view found resolved afterShape =>
              o19PresentExcludesLaterBirth nameEq keyEq protocol source (traceBeforeBlock left) (appendTransitions window suffix) exact bundle unique
                (actorLeft swap) (MkFiber own birthParent False table (Inactive Nothing)) found parent component
                (o19LocateNativeOccurrence (appendTransitions window suffix) birth (appendIntoSuffix window suffix inSuffix)
                  (OInsert (actorLeft swap) parent component) (trans labelled (cong (\owner => OInsert owner parent component) same)))
          where
            0 appendIntoSuffix : {from : SystemState name key value world error} -> (first : Transitions from (blockPreStart right)) ->
              (following : Transitions (blockPreStart right) finalState) -> OccursIn birth following -> OccursIn birth (appendTransitions first following)
            appendIntoSuffix NoTransitions following inFollowing = inFollowing
            appendIntoSuffix (MoreTransitions step rest) following inFollowing = OccursLater (appendIntoSuffix rest following inFollowing)

||| Root-inclusive selected A/O row: when the controlled name has its
||| actual source birth in the selected right body, no caller distinctness
||| or lookup premise is needed even for a root control. Same-run origin
||| membership and owned activation shape are still explicit restrictions.
export
0 o19SanctionedNativeBornControlRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState, before, rightBefore, rightAfter, birthBefore, birthAfter : SystemState name key value world error} ->
  (source : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (earlier : Transitions initial before) -> (spine : Transitions before rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter (cursorFinal current)) ->
  (exact : appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = cursorTrace current) ->
  (controlled : name) -> (action : Action name key value world error) ->
  O19LocalControl controlled action -> (labelled : transitionAction right = action) ->
  (birth : Transition birthBefore birthAfter) ->
  OccursIn birth (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (parent : Parent name) -> (component : Component key value world error) -> transitionAction birth = OInsert controlled parent component ->
  OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation current))
    (o19ControlRowInputOccurrence (cursorTrace current) earlier spine right later exact action labelled)))
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  O19OwnedPaperActivations (actorLeft swap) spine ->
  (fiber : Fiber name key value world error **
    O19ControlWordRow name key world error value protocol nameEq keyEq (cursorTrace current) earlier spine right later controlled fiber)
o19SanctionedNativeBornControlRow nameEq keyEq protocol swap source blocks bundle safety unique current earlier spine right later exact
  controlled action control labelled birth there parent component birthLabel originHere activated =
    case o19ControlRowSourceFiber nameEq keyEq protocol (cursorTrace current) earlier spine right later exact (cursorBundle current) controlled control labelled of
      (fiber ** found) => (fiber ** o19BubbleControlWordRow nameEq keyEq protocol (cursorTrace current) earlier spine right later exact
        (cursorBundle current) (cursorUnique current) (actorLeft swap) controlled control labelled fiber found activated
        (o19SanctionedRightBirthDistinctFromLeft nameEq keyEq protocol swap source blocks bundle safety unique birth there controlled parent component birthLabel))

||| Empty-history production bundles own a real root insertion for EACH
||| later Retire/Remove. Build the occurrence environment from actual native
||| Insert heads; never interpret an arbitrary priorRoots list as history.
export
0 o19BundledControlBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner, controlled : name} ->
  {coreStart, coreEnd, bundleStart, finalState, controlBefore, controlAfter : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} -> (bundle : Transitions bundleStart finalState) ->
  OrderedForcedRootBundle nameEq owner core [] bundle ->
  (step : Transition controlBefore controlAfter) -> OccursIn step bundle ->
  {action : Action name key value world error} -> O19LocalControl controlled action -> transitionAction step = action ->
  (component : Component key value world error **
    LocatedActionOccurrence (OInsert controlled Root component) bundle)
o19BundledControlBirth bundle grammar step there control labelled =
  scan bundle grammar (\edge, occurs => occurs) (\root, member => case member of _ impossible) step there labelled
  where
    0 scan :
      {start : SystemState name key value world error} -> {roots : List name} ->
      (remaining : Transitions start finalState) -> OrderedForcedRootBundle nameEq owner core roots remaining ->
      ({before, afterState : SystemState name key value world error} -> (edge : Transition before afterState) -> OccursIn edge remaining -> OccursIn edge bundle) ->
      ((root : name) -> Elem root roots -> (component : Component key value world error ** LocatedActionOccurrence (OInsert root Root component) bundle)) ->
      (chosen : Transition controlBefore controlAfter) -> OccursIn chosen remaining -> transitionAction chosen = action ->
      (component : Component key value world error ** LocatedActionOccurrence (OInsert controlled Root component) bundle)
    scan _ (ForcedBundleInsert root component edge rest inserted reason tail) embed past _ OccursHere exact =
      void (o19ControlRejectsInsertion control root Root component (trans (sym exact) inserted))
    scan _ (ForcedBundleInsert root component edge rest inserted reason tail) embed past chosen (OccursLater next) exact =
      scan rest tail (\other, member => embed other (OccursLater member))
        (\wanted, member => case member of
          Here => (component ** o19LocateNativeOccurrence bundle edge (embed edge OccursHere) (OInsert root Root component) inserted)
          There earlier => past wanted earlier) chosen next exact
    scan {roots} _ (ForcedBundleRetire root fiber edge rest prior found parent retired tail) embed past _ OccursHere exact =
      past controlled (replace {p = \selected => Elem selected roots}
        (trans (cong actionOwner (trans (sym retired) exact)) (o19ControlOwner control)) prior)
    scan {roots} _ (ForcedBundleRemove root fiber edge rest prior found parent removed tail) embed past _ OccursHere exact =
      past controlled (replace {p = \selected => Elem selected roots}
        (trans (cong actionOwner (trans (sym removed) exact)) (o19ControlOwner control)) prior)
    scan _ (ForcedBundleRetire root fiber edge rest prior found parent retired tail) embed past chosen (OccursLater next) exact =
      scan rest tail (\other, member => embed other (OccursLater member)) past chosen next exact
    scan _ (ForcedBundleRemove root fiber edge rest prior found parent removed tail) embed past chosen (OccursLater next) exact =
      scan rest tail (\other, member => embed other (OccursLater member)) past chosen next exact

||| Embed the step of its actual located right occurrence in a joined trace.
||| The chosen edge and its native states are retained literally.
export
0 o19LocatedNativeInRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transitions first middle) -> (right : Transitions middle last) ->
  {action : Action name key value world error} -> (located : LocatedActionOccurrence action right) ->
  OccursIn (locatedTransition located) (appendTransitions left right)
o19LocatedNativeInRight (MoreTransitions step rest) right located =
  OccursLater (o19LocatedNativeInRight rest right located)
o19LocatedNativeInRight NoTransitions right (MkLocatedActionOccurrence before afterState earlier step later exact split) =
  replace {p = OccursIn step} split (fromCut earlier step later)
  where
    0 fromCut : {first, before, afterState, last : SystemState name key value world error} ->
      (earlier : Transitions first before) -> (step : Transition before afterState) -> (later : Transitions afterState last) ->
      OccursIn step (appendTransitions earlier (MoreTransitions step later))
    fromCut NoTransitions step later = OccursHere
    fromCut (MoreTransitions head rest) step later = OccursLater (fromCut rest step later)

||| A root control selected from the actual original right bundle cannot
||| alias the left actor. The empty bundle history yields the physical root
||| birth, which is then compared to the left actor's pre-opening birth.
||| No distinctness follows from a generated-child check here.
export
0 o19SanctionedBundledControlDistinct :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState, coreEnd, controlBefore, controlAfter : SystemState name key value world error} ->
  (source : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (core : Transitions (blockStart (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) coreEnd) ->
  (bundle : Transitions coreEnd (blockEnd (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  appendTransitions core bundle = blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) ->
  OrderedForcedRootBundle nameEq (actorRight swap) core [] bundle ->
  (step : Transition controlBefore controlAfter) -> OccursIn step bundle ->
  {controlled : name} -> {action : Action name key value world error} -> O19LocalControl controlled action -> transitionAction step = action ->
  Not (controlled = actorLeft swap)
o19SanctionedBundledControlDistinct nameEq keyEq protocol swap source blocks premises safety unique core bundle exact grammar step there control labelled =
  case o19BundledControlBirth bundle grammar step there control labelled of
    (component ** birth) => o19SanctionedRightBirthDistinctFromLeft nameEq keyEq protocol swap source blocks premises safety unique
      (locatedTransition birth) (replace {p = OccursIn (locatedTransition birth)} exact (o19LocatedNativeInRight core bundle birth))
      controlled Root component (locatedAction birth)
