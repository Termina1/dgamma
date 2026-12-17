module DGamma.R278OwnedReached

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
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278NativeReached
import DGamma.R278TargetSite
import DGamma.R278OriginalSiteMember
import DGamma.R278TargetSiteStart
import DGamma.R278OwnedSiteBoundary
import DGamma.R278OwnedMeasuredSite

%default total
%unbound_implicits off

||| Build the selector and true BlockBefore fields together from the same
||| measured sites. Numeric order is a consequence of the actual source
||| decomposition; the returned order is on the physical reached tape.
public export
0 r278OwnedReached :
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
  O19ReachedUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique (nativeWhole target)
r278OwnedReached nameEq keyEq protocol swap source blocks bundle safety unique target =
  MkO19ReachedUnconditionalObligation
    (\actor, member => measuredBlock (r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target (r278TargetSite swap member)))
    (\early, late, earlyIn, lateIn, order => physicalOrder (choose earlyIn) (choose lateIn)
      (r278OwnedSiteBoundary nameEq keyEq protocol swap source blocks bundle safety (r278TargetSite swap earlyIn) (r278TargetSite swap lateIn) order))
  where
    0 choose : {actor : name} -> (member : Elem actor targetOrder) ->
      O19MeasuredBlock name key world error value nameEq keyEq actor (cursorTrace (columnCursor (expandedRun (nativeWhole target))))
        (r278TargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) (r278TargetSite swap member))
        (actorBlockTransitionCount (decomposedBlock blocks actor
          (r278OriginalSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (r278TargetSite swap member))))
    choose member = r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target (r278TargetSite swap member)
    0 physicalOrder : {early, late : name} -> {earlyStart, earlyWidth, lateStart, lateWidth : Nat} ->
      (a : O19MeasuredBlock name key world error value nameEq keyEq early (cursorTrace (columnCursor (expandedRun (nativeWhole target)))) earlyStart earlyWidth) ->
      (b : O19MeasuredBlock name key world error value nameEq keyEq late (cursorTrace (columnCursor (expandedRun (nativeWhole target)))) lateStart lateWidth) ->
      LTE (earlyStart + earlyWidth) lateStart ->
      BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (expandedRun (nativeWhole target)))) early late (measuredBlock a) (measuredBlock b)
    physicalOrder a b bound = o19BlockBeforeByCount (cursorTrace (columnCursor (expandedRun (nativeWhole target)))) (measuredBlock a) (measuredBlock b)
      (replace {p = \ends => LTE (fst ends) (snd ends)}
        (sym (cong2 MkPair (trans (o19PrefixThroughCount (measuredBlock a)) (cong2 (+) (measuredStart a) (measuredWidth a))) (measuredStart b))) bound)
