module DGamma.L2R23ArbitraryDistanceBounds

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22GroupMeasure
import DGamma.L2R23GroupRanks
import Data.Bool
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| For an arbitrarily large native same-anchor group, the original target
||| is exactly cut + physical catalog rank, and is never after the actual
||| birth. Neither equality nor the physical lower bound is assumed.
export
0 nativeSameAnchorTargetBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, owner : name} -> {seedComp : Component key value world error} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {post : Transitions first last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (run : ObservedGroupTail name key world error value ne ke base post) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run))) ->
  (targetPosition ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run)
      (catalogOrdinal entry) = S (soleReleaseSlot ready) + length (earlierInCatalog member),
   LTE (S (soleReleaseSlot ready) + length (earlierInCatalog member)) (catalogOrdinal entry))
nativeSameAnchorTargetBound {name} {key} {world} {error} {value} {ne} {ke} {seed} {owner} {seedComp} {pre} {post}
  base ready seedCheck run entry member =
  (targetAtNativeRank ne ke cut whole allAnchored entry member, rankPhysicalFloor (replace {p = SlotOrder cut} (sym catalog) ord) member)
  where
    0 cut : Nat
    cut = S (soleReleaseSlot ready)
    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions pre (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) post))
    whole = orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run
    0 firstEntry : RootCatalogEntry name key world error value
    firstEntry = MkRootCatalogEntry (transitionCount pre + 0) seed seedComp
    0 laterEntries : List (RootCatalogEntry name key world error value)
    laterEntries = scanRootCatalog (S (catalogOrdinal firstEntry)) (observedGroupTrail run)
    0 catalog : scanRootCatalog 0 whole = firstEntry :: laterEntries
    catalog = fst (orderedWholeScans base ready seedCheck run seedComp cut)
    0 ord : SlotOrder cut (firstEntry :: laterEntries)
    ord = SlotBirth (replace {p = \earlier => LTE earlier (catalogOrdinal firstEntry)} (releaseCompletesPrefix ready) (lteAddRight (transitionCount pre)))
      (nativeSlotOrder (S (catalogOrdinal firstEntry)) (observedGroupTrail run))
    0 allAnchored : (r : RootCatalogEntry name key world error value) -> (0 appears : Elem r (scanRootCatalog 0 whole)) ->
      anchorOf ne ke whole (catalogOrdinal r) = Just cut
    allAnchored r appears = nativeGroupCommonAnchor {ne} {ke} {seed} {owner} {seedComp} base ready seedCheck run r appears
