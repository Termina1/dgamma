module DGamma.R278BeforeNativeFrame

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19UntouchedAttachedSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278OriginalSiteMember
import DGamma.R278NativeReached
import DGamma.R278SelectedSchedule

%default total
%unbound_implicits off

||| Native grammar for an actual prefix membership. Its complete physical
||| range is ahead of the crossing schedule on this exact column tape.
public export
0 r278BeforeNativeFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  {selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique} ->
  (target : R278NativeReached name key world error value nameEq keyEq protocol swap source blocks bundle safety unique selected) ->
  {owner : name} -> (member : Elem owner (actorPrefix swap)) ->
  O19MeasuredBlock name key world error value nameEq keyEq owner (cursorTrace (columnCursor (expandedRun (nativeWhole target))))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks owner
      (r278OriginalSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member)))))
    (actorBlockTransitionCount (decomposedBlock blocks owner
      (r278OriginalSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member))))
r278BeforeNativeFrame nameEq keyEq protocol swap source blocks bundle safety unique {selected} target {owner} member =
  o19ReachUntouchedGrammarInFrame nameEq keyEq protocol source (cursorTrace (columnCursor (expandedRun (nativeWhole target))))
    (cursorDerivation (columnCursor (expandedRun (nativeWhole target)))) bundle
    (cursorBundle (columnCursor (expandedRun (nativeWhole target)))) unique original
    (o19ExpandedUntouchedBeforeFrame oldLeft oldRight (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)
      (expandedRun (nativeWhole target)) original separated) framePosition
  where
    0 originalMember : Elem owner sourceOrder
    originalMember = r278OriginalSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member)
    0 original : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source
    original = decomposedBlock blocks owner originalMember
    0 oldLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    oldLeft = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)
    0 oldRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    oldRight = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)
    0 separated : BlockBefore name key world error value nameEq keyEq source owner (actorLeft swap) original oldLeft
    separated = decomposedBlocksFollowOrder blocks owner (actorLeft swap) originalMember (safetyLeftInOrder safety)
      (replace {p = BeforeIn owner (actorLeft swap)} (sym (actorBeforeExact swap))
        (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) member))
    0 framePosition : (index : Nat) -> LT index (actorBlockTransitionCount original) ->
      o19SitesPull (o19CrossingSites (cursorDerivation (columnCursor (expandedRun (nativeWhole target)))))
        (transitionCount (traceBeforeBlock original) + index) = transitionCount (traceBeforeBlock original) + index
    framePosition index bounded =
      trans (cong (\plan => o19SitesPull plan (transitionCount (traceBeforeBlock original) + index))
        (r278SelectedSchedule nameEq keyEq protocol swap source blocks bundle safety unique selected (nativeWhole target) (nativeRunExact target)))
        (o19ColumnPullStrictPrefix (transitionCount (traceBeforeBlock oldLeft)) (actorBlockTransitionCount oldLeft) (actorBlockTransitionCount oldRight)
          (transitionCount (traceBeforeBlock original) + index)
          (replace {p = \edge => LTE edge (transitionCount (traceBeforeBlock oldLeft))}
            (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock original)) index))
            (transitive (plusLteMonotoneLeft (transitionCount (traceBeforeBlock original)) (S index) (actorBlockTransitionCount original) bounded)
              (replace {p = \edge => LTE edge (transitionCount (traceBeforeBlock oldLeft))}
                (o19PrefixThroughCount original) (o19OrderedBoundaryLTE source original oldLeft separated)))))
