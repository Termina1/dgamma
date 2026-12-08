module DGamma.L2R24PhasePlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3AttachedGap
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TwoDelay
import DGamma.L2R24CompactFront
import DGamma.L2R24CompactPlacement
import DGamma.L2R24MeasuredIteration
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The original result and the old placement/production member of precisely
||| its terminal witness. Only the birth-only grammar embedding is used.
public export
record PlacedPhaseFinish (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key)
  {initial, final : SystemState name key value world error} {trace : Transitions initial final}
  (source : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) (cut : Nat) where
  constructor MkPlacedPhaseFinish
  originalPhaseIteration : PhaseIterationResult name key world error value ne ke source
  oldTerminalPlacement : PlacedBundle name key world error value ne ke (iterationTrail originalPhaseIteration) cut
  0 productionTerminalMember : DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke
    (iterationTrace originalPhaseIteration) (representativeAction oldTerminalPlacement) (representativeOrdinal oldTerminalPlacement)
