module DGamma.CP5O19PaperLeftGrammarSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19ExpandedCoreReachSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19SameChainAssemblySpike
import DGamma.CP5O19PaperBranchCompletenessSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.CP5O19GridCertificationSpike
import DGamma.CP5O19AttachedReachSpike
import DGamma.CP5O19OneSidedRootRowSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.Maybe
import DGamma.CP5O19UntouchedCoreSpike

import DGamma.CP5O19UntouchedAttachedSpike
import DGamma.CP5O19WholeRootObstructionSpike

%default total
%unbound_implicits off


||| A native selected paper-only range cannot hide a nonempty external tail.
||| This uses the actual first tail location, not the NoGeneratedChild guard.
export
0 o19PaperLabelsExcludeForcedTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last, coreEnd : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (core : Transitions (blockStart block) coreEnd) -> (tail : Transitions coreEnd (blockEnd block)) ->
  appendTransitions core tail = blockBody block ->
  OrderedForcedRootBundle nameEq owner core [] tail ->
  O19LocalLabels (O19OwnedPaperLabel owner) (actorBlockTrace block) -> transitionCount tail = Z
o19PaperLabelsExcludeForcedTail block core NoTransitions split ordered labels = Refl
o19PaperLabelsExcludeForcedTail block core (MoreTransitions step rest) split ordered labels =
  void (case o19EmptyHistoryTailBirth (MoreTransitions step rest) ordered (LTESucc LTEZero) of
    (root ** component ** birth ** _) =>
      case o19EmbedLocatedTagged (actorBlockTrace block) (MoreTransitions (beginTransition (blockOpening block)) core)
        (MoreTransitions step rest) NoTransitions
        (trans (cong (appendTransitions (MoreTransitions (beginTransition (blockOpening block)) core)) (dropEmpty (MoreTransitions step rest)))
          (cong (MoreTransitions (beginTransition (blockOpening block))) split)) birth of
            (atLocal ** _) => noRootLabel (labels atLocal))
  where
    0 dropEmpty : {a, b : SystemState name key value world error} -> (spine : Transitions a b) ->
      appendTransitions spine NoTransitions = spine
    dropEmpty NoTransitions = Refl
    dropEmpty (MoreTransitions head rest) = cong (MoreTransitions head) (dropEmpty rest)
    0 noRootLabel : {root : name} -> {component : Component key value world error} -> {tag : RuleTag} ->
      O19OwnedPaperLabel owner (OInsert root Root component) tag -> Void
    noRootLabel OwnedBeginLabel impossible
    noRootLabel OwnedIterLabel impossible
    noRootLabel OwnedFinishLabel impossible

||| Recover the selected source core from its own production grammar and
||| actual owned-paper labels. This removes a redundant core caller premise;
||| it does not enlarge the accepted left action class.
export
0 o19PaperLabelsReconstructCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  O19LocalLabels (O19OwnedPaperLabel owner) (actorBlockTrace block) -> ActorLifecycleCore nameEq owner (blockBody block)
o19PaperLabelsReconstructCore block labels = observe (blockBody block) Refl (blockActorOnly block)
  where
    0 observe : (body : Transitions (blockStart block) (blockEnd block)) -> body = blockBody block ->
      ActorLifecycleOnly nameEq owner body -> ActorLifecycleCore nameEq owner (blockBody block)
    observe _ exact (ActorWithoutForcedRoots core grammar) = replace {p = ActorLifecycleCore nameEq owner} exact grammar
    observe _ exact (ActorWithForcedRoots core grammar NoTransitions ordered) =
      replace {p = ActorLifecycleCore nameEq owner} (trans (sym (dropEmpty core)) exact) grammar
      where
        0 dropEmpty : {a, b : SystemState name key value world error} -> (spine : Transitions a b) ->
          appendTransitions spine NoTransitions = spine
        dropEmpty NoTransitions = Refl
        dropEmpty (MoreTransitions head rest) = cong (MoreTransitions head) (dropEmpty rest)
    observe _ exact (ActorWithForcedRoots core grammar (MoreTransitions step rest) ordered) =
      void (uninhabited (o19PaperLabelsExcludeForcedTail block core (MoreTransitions step rest) exact ordered labels))

||| Same checked one-sided operational row, with the original selected left
||| core derived from the genuine source labels instead of supplied anew.
export
0 o19OperationalOneSidedAttachedPaperLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (O19AtMostOneExternalBlock nameEq (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety)
o19OperationalOneSidedAttachedPaperLeft nameEq keyEq protocol swap source blocks bundle safety unique leftLabels attached =
  o19OperationalOneSidedAttachedNativeGrammar nameEq keyEq protocol swap source blocks bundle safety unique
    (o19PaperLabelsReconstructCore (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftLabels)
    leftLabels attached
