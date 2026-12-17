module DGamma.L2R74TargetFactor

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R74FilterBeforeGuard
import DGamma.L2R74TargetRows

%default total
%unbound_implicits off

||| Factor the real whole-tape computation at its strict earlier filter;
||| neither the same-anchor rank nor the competing maximum is discarded.
export
0 targetFactor : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (query : Nat) -> (earlier : List (RootCatalogEntry name key world error value)) ->
  (0 exact : filter (\e => catalogOrdinal e < query) (scanRootCatalog 0 trail) = earlier) ->
  targetPosition ne ke trail query = targetRows (anchorOf ne ke trail) (anchorOf ne ke trail query) earlier
targetFactor {name} {key} {world} {error} {value} ne ke trail query earlier exact =
  rewrite filterBeforeGuard before same (scanRootCatalog 0 trail) in
  rewrite filterBeforeGuard before (not . same) (scanRootCatalog 0 trail) in
  rewrite exact in Refl
  where
    before : RootCatalogEntry name key world error value -> Bool
    before e = catalogOrdinal e < query

    same : RootCatalogEntry name key world error value -> Bool
    same e = (==) @{the (Eq (Maybe Nat)) %search} (anchorOf ne ke trail (catalogOrdinal e)) (anchorOf ne ke trail query)
