module DGamma.L2R17PhaseInterval

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R16AnchorPhases
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Physical cut of the native trace, at an exact number of transitions.
||| Both snapshot trails are tied to the witnessed pieces, not re-executed.
public export
record PhaseNativeCut
  (name, key, world, error : Type) (value : key -> Type)
  {first, finalState : SystemState name key value world error}
  (count : Nat) (trace : Transitions first finalState) where
  constructor MkPhaseNativeCut
  cutState : SystemState name key value world error
  cutPrefix : Transitions first cutState
  cutSuffix : Transitions cutState finalState
  cutPrefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value cutPrefix
  cutSuffixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value cutSuffix
  0 exactPrefixCount : transitionCount cutPrefix = count
  0 nativeCutSplit : appendTransitions cutPrefix cutSuffix = trace

||| Back a bounded physical cut by actual prefix and suffix transitions and
||| their source snapshots. This doesn't choose where an owned core starts.
public export
0 phaseNativeCutAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  (count : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 bounded : LTE count (transitionCount trace)) ->
  PhaseNativeCut name key world error value count trace
phaseNativeCutAt Z (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) bounded =
  MkPhaseNativeCut state NoTransitions NoTransitions
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) Refl Refl
phaseNativeCutAt Z (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source step rest later) bounded =
  MkPhaseNativeCut source NoTransitions (MoreTransitions step rest)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd source)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source step rest later) Refl Refl
phaseNativeCutAt (S count) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) bounded = absurd bounded
phaseNativeCutAt (S count) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source step rest later)
  (LTESucc bounded) =
    case phaseNativeCutAt count later bounded of
      MkPhaseNativeCut cut pre post prefixTrail suffixTrail counted split =>
        MkPhaseNativeCut cut (MoreTransitions step pre) post
          (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source step pre prefixTrail)
          suffixTrail (cong S counted) (cong (MoreTransitions step) split)
