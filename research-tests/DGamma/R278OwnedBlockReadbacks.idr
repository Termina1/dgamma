module DGamma.R278OwnedBlockReadbacks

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
import DGamma.R278NativeReached
import DGamma.R278MeasuredSelectionPair
import DGamma.R278TargetSite
import DGamma.R278ClassifyNativeSite
import DGamma.R278OriginalSiteMember
import DGamma.R278TargetSiteStart
import DGamma.R278TargetAdjacentMemberships
import DGamma.R278OwnedMeasuredSite
import DGamma.R278OwnedReached
import DGamma.R278OwnedDecomposition
import DGamma.R278OwnedOperation

%default total
%unbound_implicits off

||| Read the operational decomposition at the actual adjacent target
||| memberships. Both moved selections reduce to the stored measurements;
||| no comparison to a historical opaque selection is needed.
public export
0 r278OwnedBlockReadbacks :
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
  (rightIn : Elem (actorRight swap) targetOrder ** leftIn : Elem (actorLeft swap) targetOrder **
    ((r278TargetSite swap rightIn = O19SiteRight, r278TargetSite swap leftIn = O19SiteLeft),
     (decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target))
        (actorRight swap) rightIn = measuredBlock (fst (nativeMeasured target)),
      decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target))
        (actorLeft swap) leftIn = measuredBlock (snd (nativeMeasured target)))))
r278OwnedBlockReadbacks nameEq keyEq protocol swap source blocks bundle safety unique target =
  case r278TargetAdjacentMemberships swap of
    (rightIn ** leftIn ** (rightAt, leftAt)) =>
      (rightIn ** leftIn ** ((rightAt, leftAt),
        (cong (\site => measuredBlock (r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target site)) rightAt,
         cong (\site => measuredBlock (r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target site)) leftAt)))
