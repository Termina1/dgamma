module DGamma.L2R18LocalIntervals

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
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R9OrdinalScan
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R14PhaseRelease
import DGamma.L2R15PhaseActor
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16AnchorSegments
import DGamma.L2R16ProductionBridge
import DGamma.L2R17PhaseInterval
import DGamma.L2R18ForcedPhases
import DGamma.L2R18NativePassage
import DGamma.L2R18AnchorPassage
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce a local interval using ONLY the native release scan and owner's
||| accepted history in this trail. No later root or global phase is needed.
export
0 localIntervalFromReleaseScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (actor : name) -> (component : Component key value world error) -> (ordinal : Nat) ->
  (0 member : Elem ordinal (releaseOrdinalScan nameEq keyEq component trail)) ->
  (0 observed : head' (drop ordinal (phaseEvents nameEq trail)) = Just (Just actor, False)) ->
  (0 accepted : phaseReleaseCheck nameEq actor 0 ordinal False (phaseEvents nameEq trail) = True) ->
  NativePhaseInterval name key world error value nameEq actor component trace ordinal
localIntervalFromReleaseScan {name} {key} {world} {error} {value} {trace} nameEq keyEq trail actor component ordinal member observed accepted =
  case phaseReleaseAtOrdinal nameEq keyEq component trail ordinal member of
    ((authentic ** release) ** exact) =>
      replace {p = \selected => NativePhaseInterval name key world error value nameEq selected component trace ordinal}
        (sym (phaseReleaseActorIdentity nameEq trail authentic actor component release ordinal False exact observed))
        (intervalAtAcceptedOrdinal nameEq trail authentic component ordinal release exact
          (replace {p = \selected => phaseReleaseCheck nameEq selected 0 ordinal False (phaseEvents nameEq trail) = True}
            (phaseReleaseActorIdentity nameEq trail authentic actor component release ordinal False exact observed) accepted))
