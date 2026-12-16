module DGamma.L2R88PrefixInventoryAnchor

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan

%default total
%unbound_implicits off

||| Only the release scan is confined to the common native prefix. The
||| eligibility filter keeps the complete given ordered birth inventory,
||| including rows born at the cut or beyond it, at their own birth bounds.
public export
prefixInventoryAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut : SystemState name key value world error} -> {0 past : Transitions first cut} ->
  DecEq name -> DecEq key -> DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past ->
  List (RootCatalogEntry name key world error value) -> Nat -> Maybe Nat
prefixInventoryAnchor ne ke base rows query = lastReleaseCut
  (concatMap (\entry => scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) base)
    (filter (\entry => catalogOrdinal entry <= query) rows))
