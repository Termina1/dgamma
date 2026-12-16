module DGamma.R278OwnedMeasuredSite

import Data.List.Elem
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
import DGamma.R278MeasuredSelectionPair
import DGamma.R278NativeReached
import DGamma.R278OriginalSiteMember
import DGamma.R278TargetSiteStart
import DGamma.R278BeforeNativeFrame
import DGamma.R278AfterNativeFrame

%default total
%unbound_implicits off

||| Select on the explicit native coordinates. The two middle constructors
||| project the already measured pair; exterior constructors use native frames.
public export
0 r278OwnedMeasuredSite :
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
  {owner : name} -> (site : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) owner) ->
  O19MeasuredBlock name key world error value nameEq keyEq owner (cursorTrace (columnCursor (expandedRun (nativeWhole target))))
    (r278TargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) site)
    (actorBlockTransitionCount (decomposedBlock blocks owner (r278OriginalSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) site)))
r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target O19SiteRight = fst (nativeMeasured target)
r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target O19SiteLeft = snd (nativeMeasured target)
r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target (O19SiteBefore member) =
  r278BeforeNativeFrame nameEq keyEq protocol swap source blocks bundle safety unique target member
r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target (O19SiteAfter member) =
  r278AfterNativeFrame nameEq keyEq protocol swap source blocks bundle safety unique target member
