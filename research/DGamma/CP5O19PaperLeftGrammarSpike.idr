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
