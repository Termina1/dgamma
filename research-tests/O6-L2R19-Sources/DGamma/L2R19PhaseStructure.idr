module DGamma.L2R19PhaseStructure

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R19IndexedCore
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The observed maximum fixes the exclusive END of this very phase core.
||| No statement about phaseScanOk or accepted seeds is needed.
export
0 phasePhysicalEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace} ->
  {entry : RootCatalogEntry name key world error value} ->
  (phase : ForcedRootPhase name key world error value nameEq keyEq trail entry) -> (cut : Nat) ->
  (0 actual : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just cut) ->
  transitionCount (phasePrefix phase) + transitionCount (phaseCore phase) = cut
phasePhysicalEnd phase cut actual = trans
  (cong (transitionCount (phasePrefix phase) +) (phaseReleaseEndsCore phase))
  (justInjective (trans (sym (phaseAnchorEquation phase)) actual))
