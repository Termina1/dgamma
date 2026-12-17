module DGamma.L2R74EarlierCoordinates

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R14PhaseRelease
import DGamma.L2R23GroupRanks
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R74QuietExtension
import DGamma.L2R74TargetFactor
import DGamma.L2R74TargetRows
import DGamma.L2R74TargetRowsAgreement

%default total
%unbound_implicits off

||| Earlier physical rows keep their ordered rank prefix, their actual
||| anchor, and their full target when a native suffix is appended.
export
0 earlierCoordinates : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, pivot, final : SystemState name key value world error} ->
  {past : Transitions initial pivot} -> {whole : Transitions initial final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (seed : Component key value world error) -> (query : Nat) -> (0 early : LT query (transitionCount past)) ->
  (filter (\e => catalogOrdinal e < query) (scanRootCatalog 0 trail) = filter (\e => catalogOrdinal e < query) (scanRootCatalog 0 base),
   anchorOf ne ke trail query = anchorOf ne ke base query,
   targetPosition ne ke trail query = targetPosition ne ke base query)
earlierCoordinates {name} {key} {world} {error} {value} {ne} {ke} {past}
    (MkQuietExtension tail seen Refl quiet) base trail seed query early =
  (rank, keepAnchor query early,
   trans (targetFactor ne ke trail query rows rank)
    (trans (targetRowsAgreement (anchorOf ne ke trail) (anchorOf ne ke base)
      (anchorOf ne ke trail query) (anchorOf ne ke base query) rows (keepAnchor query early) rowAnchor)
      (sym (targetFactor ne ke base query rows Refl))))
  where
    before : RootCatalogEntry name key world error value -> Bool
    before e = catalogOrdinal e < query

    0 rows : List (RootCatalogEntry name key world error value)
    rows = filter before (scanRootCatalog 0 base)

    0 suffix : List (RootCatalogEntry name key world error value)
    suffix = scanRootCatalog (transitionCount past) seen

    0 reject : (e : RootCatalogEntry name key world error value) -> (0 member : Elem e suffix) -> before e = False
    reject e member = snd (rankComparison (catalogOrdinal e) query)
      (transitive (lteSuccLeft early) (rootCatalogAtOrAfterOffset (transitionCount past) seen e member))

    0 rank : filter before (scanRootCatalog 0 trail) = rows
    rank = trans (cong (filter before) (catalogOnNativeAppend ne ke seed base seen trail))
      (trans (filterAppend before (scanRootCatalog 0 base) suffix)
        (trans (cong (rows ++) (trans (cong (filter before) (sym (appendNilRightNeutral suffix)))
          (filterOrderedSplit before suffix [] reject (\_, no => absurd no)))) (appendNilRightNeutral rows)))

    0 keepAnchor : (slot : Nat) -> (0 beforeCut : LT slot (transitionCount past)) ->
      anchorOf ne ke trail slot = anchorOf ne ke base slot
    keepAnchor slot beforeCut = nativePrefixAnchor ne ke seed base seen trail slot beforeCut

    0 rowAnchor : (e : RootCatalogEntry name key world error value) -> (0 member : Elem e rows) ->
      anchorOf ne ke trail (catalogOrdinal e) = anchorOf ne ke base (catalogOrdinal e)
    rowAnchor e member = keepAnchor (catalogOrdinal e)
      (catalogBirthBeforeEnd base e (phaseFilterMember before e (scanRootCatalog 0 base) member))
