module DGamma.L2R87EligibleReleaseAnchorPresent

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R7PlacedCoverage
import DGamma.L2R27ReleaseMaximum

%default total
%unbound_implicits off

||| One eligible catalog row and a genuine hit in its bounded scan prove
||| the maximum input nonempty. The hit need not attain that maximum.
export
0 eligibleReleaseAnchorPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (query : Nat) -> (seed : RootCatalogEntry name key world error value) ->
  (0 born : Elem seed (scanRootCatalog 0 trail)) -> (0 eligible : LTE (catalogOrdinal seed) query) ->
  (release : Nat) -> (0 hit : Elem release (scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) trail)) ->
  Not (anchorOf ne ke trail query = Nothing)
eligibleReleaseAnchorPresent ne ke trail query seed born eligible release hit absent =
  nonempty (concatMap scan (filter keep (scanRootCatalog 0 trail)))
    (nativeFlattenHit scan (filter keep (scanRootCatalog 0 trail)) seed
      (filterMemberObserved keep seed born True (lteToLeTrue eligible) Refl) release hit) absent
  where
    keep : RootCatalogEntry name key world error value -> Bool
    keep entry = catalogOrdinal entry <= query

    scan : RootCatalogEntry name key world error value -> List Nat
    scan entry = scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail

    0 nonempty : (releases : List Nat) -> (0 present : Elem release releases) -> Not (lastReleaseCut releases = Nothing)
    nonempty [] present _ = absurd present
    nonempty (_ :: _) _ Refl impossible
