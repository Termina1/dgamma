module DGamma.L2R88PrefixMaximumSeed

import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R13PhaseEntry
import DGamma.L2R14PhaseRelease
import DGamma.L2R27ReleaseMaximum
import DGamma.L2R88BoundedReleaseToOmega
import DGamma.L2R88PrefixInventoryAnchor

%default total
%unbound_implicits off

||| For a real attained anchor, invert the maximum and then the ordered
||| concatMap. The same eligible seed owns the bounded hit and the filtered
||| omega hit at the predecessor slot, physically inside the prefix.
export
0 prefixMaximumSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut : SystemState name key value world error} -> {past : Transitions first cut} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (rows : List (RootCatalogEntry name key world error value)) -> (query, anchor : Nat) ->
  (0 attained : prefixInventoryAnchor ne ke base rows query = Just anchor) ->
  (S (pred anchor) = anchor, LT (pred anchor) (transitionCount past),
    (seed : RootCatalogEntry name key world error value **
      (Elem seed rows, (catalogOrdinal seed <= query) = True,
       Elem (pred anchor) (scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) base),
       Elem (pred anchor) (filter (\n => n < catalogOrdinal seed) (releaseOrdinalScan ne ke (catalogComponent seed) base)))))
prefixMaximumSeed {name} {key} {world} {error} {value} ne ke base rows query anchor attained =
  case phaseMaximumIndex
      (concatMap (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) base)
        (filter (\e => catalogOrdinal e <= query) rows)) anchor attained of
    (hit, exclusive) => case nativeFlattenBound
        (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) base)
        sourceOf (filter (\e => catalogOrdinal e <= query) rows) fromSeed (pred anchor) hit of
      (seed ** (member, eligible, bounded)) => case boundedReleaseToOmega ne ke (catalogComponent seed) base
          (catalogOrdinal seed) (pred anchor) bounded of
        (early, omega) => (exclusive, early, (seed ** (member, eligible, bounded, omega)))
  where
    0 sourceOf : Nat -> Type
    sourceOf slot = (seed : RootCatalogEntry name key world error value **
      (Elem seed rows, (catalogOrdinal seed <= query) = True,
       Elem slot (scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) base)))

    0 fromSeed : (seed : RootCatalogEntry name key world error value) ->
      (0 kept : Elem seed (filter (\e => catalogOrdinal e <= query) rows)) ->
      (slot : Nat) -> (0 hit : Elem slot (scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) base)) -> sourceOf slot
    fromSeed seed kept slot hit = (seed ** (phaseFilterMember (\e => catalogOrdinal e <= query) seed rows kept,
      witnessedFilterTest (\e => catalogOrdinal e <= query) rows seed kept, hit))
