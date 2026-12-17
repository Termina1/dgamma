module DGamma.L2R88QuietInventoryAnchor

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R32PrefixCausality
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietPrefixReleaseScan
import DGamma.L2R88PrefixInventoryAnchor

%default total
%unbound_implicits off

||| Restrict only event observation, to the actual quiet-extension prefix.
||| Preserve the order and multiplicity of the input to the maximum; its
||| inclusive query still ranges over the full tape's own birth catalog.
export
0 quietInventoryAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, cut, final : SystemState name key value world error} ->
  {past : Transitions first cut} -> {run : Transitions first final} ->
  (region : QuietExtension ne ke past run) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) -> (query : Nat) ->
  anchorOf ne ke whole query = prefixInventoryAnchor ne ke base (scanRootCatalog 0 whole) query
quietInventoryAnchor {ne} {ke} region base whole query = cong lastReleaseCut
  (concatMapOnMembers (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) whole)
    (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) base)
    (filter (\e => catalogOrdinal e <= query) (scanRootCatalog 0 whole))
    (\e, _ => quietPrefixReleaseScan region base whole (catalogComponent e) 0 (catalogOrdinal e)))
