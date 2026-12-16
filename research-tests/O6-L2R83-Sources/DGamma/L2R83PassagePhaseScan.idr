module DGamma.L2R83PassagePhaseScan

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
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R18NativePassage
import DGamma.L2R74QuietExtension
import DGamma.L2R83AllFromMembers
import DGamma.L2R83LatePhaseRow

%default total
%unbound_implicits off

||| Transfer the entire actual scanner from the earlier root placement
||| (new/right) to the later placement (old/left). No native step is run
||| backwards; both native traces and their quiet suffixes are inputs.
export
0 passagePhaseScan : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  (0 checked : phaseScanOk ne ke right = True) -> phaseScanOk ne ke left = True
passagePhaseScan {ne} {ke} passage oldQuiet newQuiet base left right skip checked =
  allFromMembers (\entry => maybe True (\anchor => anchor <= catalogOrdinal entry &&
      any (phaseAnchorSeedCheck ne ke left entry anchor) (scanRootCatalog 0 left))
      (anchorOf ne ke left (catalogOrdinal entry))) (scanRootCatalog 0 left)
    (\entry, member => latePhaseRow passage oldQuiet newQuiet base left right skip entry member
      (anchorOf ne ke left (catalogOrdinal entry)) Refl checked)
