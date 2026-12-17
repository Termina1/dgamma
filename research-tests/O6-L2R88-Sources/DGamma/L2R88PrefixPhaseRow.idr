module DGamma.L2R88PrefixPhaseRow

import Prelude.Interfaces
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
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R31CausalAnchor
import DGamma.L2R74QuietExtension
import DGamma.L2R83AnyFromMember
import DGamma.L2R88PrefixInventoryAnchor
import DGamma.L2R88QuietInventoryAnchor
import DGamma.L2R88PrefixMaximumSeed
import DGamma.L2R88PrefixAttainedPhases
import DGamma.L2R88PrefixSeedAccepts

%default total
%unbound_implicits off

||| Rebuild a literal full-scanner row. A Just anchor uses a genuine
||| maximum seed, the required prefix guard and the independent full cap.
export
0 prefixPhaseRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, cut, final : SystemState name key value world error} ->
  {past : Transitions first cut} -> {run : Transitions first final} ->
  (region : QuietExtension ne ke past run) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (0 phases : PrefixAttainedPhases ne ke base (scanRootCatalog 0 whole)) ->
  (query : RootCatalogEntry name key world error value) -> (0 member : Elem query (scanRootCatalog 0 whole)) ->
  (seen : Maybe Nat) -> (0 exact : anchorOf ne ke whole (catalogOrdinal query) = seen) ->
  maybe True (\anchor => anchor <= catalogOrdinal query &&
    any (phaseAnchorSeedCheck ne ke whole query anchor) (scanRootCatalog 0 whole)) seen = True
prefixPhaseRow region base whole phases query member Nothing exact = Refl
prefixPhaseRow {ne} {ke} region base whole phases query member (Just anchor) exact =
  case prefixMaximumSeed ne ke base (scanRootCatalog 0 whole) (catalogOrdinal query) anchor attained of
    (exclusive, early, (seed ** (born, eligible, bounded, omega))) =>
      cong2 (\before, hit => before && hit)
        (lteToLeTrue (anchorDoesNotSeeFuture ne ke whole (catalogOrdinal query) anchor exact))
        (anyFromMember (phaseAnchorSeedCheck ne ke whole query anchor) (scanRootCatalog 0 whole) born
          (prefixSeedAccepts region base whole query seed anchor born eligible bounded omega early
            (phases (pred anchor) (query ** (member, trans attained (cong Just (sym exclusive)))))))
  where
    0 attained : prefixInventoryAnchor ne ke base (scanRootCatalog 0 whole) (catalogOrdinal query) = Just anchor
    attained = trans (sym (quietInventoryAnchor region base whole (catalogOrdinal query))) exact
