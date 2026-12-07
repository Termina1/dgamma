module DGamma.L2R18ForcedPhases

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7CatalogBirth
import DGamma.L2R7Classifier
import DGamma.L2R7ObservedAny
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R13PhaseEntry
import DGamma.L2R14PhaseRelease
import DGamma.L2R14PhaseSeed
import DGamma.L2R15PhaseActor
import DGamma.L2R17PhaseInterval
import DGamma.L2R18ReleaseInterval
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Move from the inclusive release ordinal to its exclusive end count.
export
0 intervalExclusiveOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  {nameEq : DecEq name} -> {actor : name} -> {component : Component key value world error} ->
  {position : Nat} ->
  (interval : NativePhaseInterval name key world error value nameEq actor component trace position) ->
  transitionCount (intervalPrefix interval) + S (locatedActionOrdinal (releaseOccurrence (intervalRelease interval))) = S position
intervalExclusiveOrdinal interval =
  trans (sym (plusSuccRightSucc (transitionCount (intervalPrefix interval))
    (locatedActionOrdinal (releaseOccurrence (intervalRelease interval)))))
    (cong S (intervalReleaseGlobalOrdinal interval))
