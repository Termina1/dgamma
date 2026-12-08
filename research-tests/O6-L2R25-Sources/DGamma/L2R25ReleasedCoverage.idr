module DGamma.L2R25ReleasedCoverage

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R7PlacedCoverage
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23GroupRanks
import DGamma.L2R24CompactPlacement
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import DGamma.L2R25ReleasedGroup
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Every catalog member has an actual CP3 attachment at its physical
||| ordinal, not merely membership of a list or the seed's occurrence.
export
0 releasedProductionCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} -> {initial, boundary, first, oldEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  {source : StableSchedule ne ke actor eligible base n old} ->
  (result : ReleasedGroupCompaction name key world error value ne ke actor seed eligible seedComp episode base seedCheck n source) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule (compactedGroup result))))) ->
  DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke
    (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
      (compactTrace (compactedGroup result)))) (OInsert (catalogRoot entry) Root (catalogComponent entry)) (catalogOrdinal entry)
releasedProductionCoverage {name} {key} {world} {error} {value} {ne} {ke} {actor} {seed} {seedComp} {initial}
  episode base ready seedCheck result entry member = productionBundleMember
    (placedCatalogCoverage (releasedPlacement result) entry
      (replace {p = Elem entry} (sym (placedCatalogAllAt ne ke (transitionCount (episodePrefixTrace episode)) reached allAtCut)) member))
  where
    0 reached : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
        (compactTrace (compactedGroup result))))
    reached = wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule (compactedGroup result))
    0 allAtCut : (root : RootCatalogEntry name key world error value) -> (0 appears : Elem root (scanRootCatalog 0 reached)) ->
      anchorOf ne ke reached (catalogOrdinal root) = Just (transitionCount (episodePrefixTrace episode))
    allAtCut root appears = trans (nativeGroupCommonAnchor {ne} {ke} {seed} {owner = actor} {seedComp} base ready seedCheck
      (observeStableSchedule (compactSchedule (compactedGroup result))) root appears) (cong Just (sym (releaseCompletesPrefix ready)))
