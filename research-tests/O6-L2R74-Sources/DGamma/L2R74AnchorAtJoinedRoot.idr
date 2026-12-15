module DGamma.L2R74AnchorAtJoinedRoot

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R22SelectedObservations
import DGamma.L2R23GroupRanks
import DGamma.L2R23SelectedPhase
import DGamma.L2R32PrefixCausality
import DGamma.L2R74CatalogThroughMember
import DGamma.L2R74NativeJoinMember
import DGamma.L2R74NativeWindowFull
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietPrefixReleaseScan

%default total
%unbound_implicits off

||| Use the actual moved member's inclusive rank. Earlier rows retain
||| their own bounds on the shared prefix. Only the moved seed row uses
||| native-window saturation; each whole-tape suffix has already been
||| proved guard-false for every payload.
export
0 anchorAtJoinedRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, pivot, final : SystemState name key value world error} ->
  {past : Transitions initial pivot} -> {whole : Transitions initial final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (root : name) -> (comp : Component key value world error) -> (extra : Nat) ->
  (later : List (RootCatalogEntry name key world error value)) ->
  (0 split : scanRootCatalog 0 trail = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past + extra) root comp :: later) ->
  anchorOf ne ke trail (transitionCount past + extra) = lastReleaseCut
    (concatMap (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) base) (scanRootCatalog 0 base) ++
      nativeReleaseWindow ne ke comp 0 (transitionCount past) past)
anchorAtJoinedRoot {name} {key} {world} {error} {value} {ne} {ke} {past} region base trail root comp extra later split =
  case nativeJoinMember trail prior later selected split of
    (member ** earlier) => cong lastReleaseCut (trans
      (cong (concatMap wholeScan) (trans (catalogThroughMember selected (nativeSlotOrder 0 trail) member) (cong (++ [selected]) earlier)))
      (trans (foldlAppend (\acc, row => acc ++ wholeScan row) [] prior [selected])
        (cong2 (++) (concatMapOnMembers wholeScan prefixScan prior sameRow) selectedScan)))
  where
    0 prior : List (RootCatalogEntry name key world error value)
    prior = scanRootCatalog 0 base

    0 selected : RootCatalogEntry name key world error value
    selected = MkRootCatalogEntry (transitionCount past + extra) root comp

    wholeScan : RootCatalogEntry name key world error value -> List Nat
    wholeScan e = scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) trail

    prefixScan : RootCatalogEntry name key world error value -> List Nat
    prefixScan e = scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) base

    0 sameRow : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e prior) -> wholeScan e = prefixScan e
    sameRow e present = quietPrefixReleaseScan region base trail (catalogComponent e) 0 (catalogOrdinal e)

    0 selectedScan : wholeScan selected = nativeReleaseWindow ne ke comp 0 (transitionCount past) past
    selectedScan = trans (quietPrefixReleaseScan region base trail comp 0 (transitionCount past + extra))
      (trans (releaseScanFromWindow ne ke comp 0 (transitionCount past + extra) base)
        (nativeWindowFull ne ke comp past 0 extra))
