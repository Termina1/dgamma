module DGamma.L2R83LatePhaseRow

import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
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
import DGamma.L2R7ObservedAny
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R18NativePassage
import DGamma.L2R74QuietExtension
import DGamma.L2R83LateAnchorSeed
import DGamma.L2R83AnyFromMember

%default total
%unbound_implicits off

||| Rebuild a late scanner row at its own observed anchor. Nothing is
||| vacuous; Just uses an actual accepted seed and the late ordinal cap.
export
0 latePhaseRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) ->
  (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (late : RootCatalogEntry name key world error value) -> (0 member : Elem late (scanRootCatalog 0 left)) ->
  (seen : Maybe Nat) -> (0 exact : anchorOf ne ke left (catalogOrdinal late) = seen) ->
  (0 checked : phaseScanOk ne ke right = True) ->
  maybe True (\anchor => anchor <= catalogOrdinal late &&
    any (phaseAnchorSeedCheck ne ke left late anchor) (scanRootCatalog 0 left)) seen = True
latePhaseRow passage oldQuiet newQuiet base left right skip late member Nothing exact checked = Refl
latePhaseRow {ne} {ke} passage oldQuiet newQuiet base left right skip late member (Just anchor) exact checked =
  case lateAnchorSeed passage oldQuiet newQuiet base left right skip late member anchor exact checked of
    (cap, MkAnyHit mate present accepts) => cong2 (\before, hit => before && hit) cap
      (anyFromMember (phaseAnchorSeedCheck ne ke left late anchor) (scanRootCatalog 0 left) present accepts)
