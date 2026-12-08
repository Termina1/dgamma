module DGamma.L2R26StableFront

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
import DGamma.L2R6FrontNormal
import DGamma.L2R7PlacedCoverage
import DGamma.L2R8OriginMembership
import DGamma.L2R10PhaseScan
import DGamma.L2R14PhaseRelease
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22GroupFront
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupRanks
import DGamma.L2R24CompactFront
import DGamma.L2R25StableSchedule
import DGamma.L2R25StablePhase
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The old accumulator chooses one real member of a nonempty catalog.
||| If every candidate is anchored, the observed result is forced.
export
0 nonemptyAnchoredOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {wholeTrace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (cut : Nat) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value wholeTrace) ->
  (items : List (RootCatalogEntry name key world error value)) ->
  (0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item items) ->
    anchorOf ne ke whole (catalogOrdinal item) = Just cut) ->
  (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item items) ->
  originForced ne ke whole (map pred (lastReleaseCut (map catalogOrdinal items))) = True
nonemptyAnchoredOrigin ne ke cut whole [] each item appears = absurd appears
nonemptyAnchoredOrigin ne ke cut whole (head :: rest) each item appears =
  case phaseMapMember catalogOrdinal (head :: rest) (foldl max (catalogOrdinal head) (map catalogOrdinal rest))
    (foldMaximumMember (map catalogOrdinal (head :: rest)) (map catalogOrdinal rest) (catalogOrdinal head) Here
      (\_, later => There later)) of
    (entry ** (member, at)) => rewrite sym at in rewrite each entry member in Refl
