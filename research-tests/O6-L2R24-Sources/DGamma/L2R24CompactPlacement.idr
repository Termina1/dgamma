module DGamma.L2R24CompactPlacement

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
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7PlacedCoverage
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23GroupRanks
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R23TwoDelayPhases
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Once every scanned entry is assigned the same cut, placedRootsAt
||| keeps the complete chronological catalog. No membership oracle.
export
0 placedCatalogAllAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (cut : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (scanRootCatalog 0 trail)) ->
    anchorOf ne ke trail (catalogOrdinal item) = Just cut) ->
  placedRootsAt ne ke trail cut = scanRootCatalog 0 trail
placedCatalogAllAt ne ke cut trail each = keepAll (scanRootCatalog 0 trail) each
  where
    0 cutReflexive : (n : Nat) -> (n == n) = True
    cutReflexive Z = Refl
    cutReflexive (S n) = cutReflexive n
    0 keepAll : (items : List (RootCatalogEntry name key world error value)) ->
      (0 atCut : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item items) ->
        anchorOf ne ke trail (catalogOrdinal item) = Just cut) ->
      filter (\entry => anchorOf ne ke trail (catalogOrdinal entry) == Just cut) items = items
    keepAll [] atCut = Refl
    keepAll (item :: rest) atCut = rewrite atCut item Here in rewrite cutReflexive cut in
      cong (item ::) (keepAll rest (\next, appears => atCut next (There appears)))

||| The actual compact interval, its birth-only attached member and every
||| member of its native catalog. No independently evaluated compact run.
public export
record CompactBirthBody (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (actor, seed, second, third : name)
  (seedComp, secondComp, thirdComp : Component key value world error)
  {initial, last : SystemState name key value world error}
  (trace : Transitions initial last) (cut : Nat) where
  constructor MkCompactBirthBody
  compactMember : DGamma.L2R3AttachedGap.AttachedBundleOccurrence name key world error value ne ke trace (OInsert seed Root seedComp) cut
  compactBirthTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (memberBundle compactMember)
  0 compactBundleStarts : bundleOffset compactMember = cut
  0 compactBundleCatalog : scanRootCatalog (bundleOffset compactMember) compactBirthTrail =
    [MkRootCatalogEntry cut seed seedComp, MkRootCatalogEntry (S cut) second secondComp, MkRootCatalogEntry (S (S cut)) third thirdComp]
