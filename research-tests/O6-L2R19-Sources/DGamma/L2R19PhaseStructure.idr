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

||| A strict earlier lifecycle forces at least two edges in the core:
||| one life and the final Remove. Thus its start is no later than end-2.
export
0 phaseStartsByPenultimate : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace} ->
  {entry : RootCatalogEntry name key world error value} ->
  (phase : ForcedRootPhase name key world error value nameEq keyEq trail entry) -> (slot : Nat) ->
  (0 actual : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just (S (S slot))) ->
  LTE (transitionCount (phasePrefix phase)) slot
phaseStartsByPenultimate phase slot actual =
  spanBound (transitionCount (phasePrefix phase)) (transitionCount (phaseCore phase))
    (replace {p = LTE 2} (sym (phaseReleaseEndsCore phase))
      (LTESucc (transitive (LTESucc LTEZero) (phaseLifeBeforeRelease phase))))
    (phasePhysicalEnd phase (S (S slot)) actual)
  where
    0 spanBound : (left, size : Nat) -> (0 two : LTE 2 size) ->
      (0 atEnd : left + size = S (S slot)) -> LTE left slot
    spanBound left size two atEnd =
      case replace {p = \end => LTE (S (S left)) end} atEnd
        (replace {p = \start => LTE start (left + size)}
          (sym (trans (cong S (trans (cong S (sym (plusZeroRightNeutral left))) (plusSuccRightSucc left 0)))
            (plusSuccRightSucc left 1)))
          (plusLteMonotoneLeft left 2 size two)) of
        LTESucc (LTESucc bound) => bound

||| A root input at the penultimate slot is structurally incompatible
||| with an owned phase ending at the observed anchor two edges later.
export
0 phasePenultimateRootContradiction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace} ->
  {entry : RootCatalogEntry name key world error value} ->
  (phase : ForcedRootPhase name key world error value nameEq keyEq trail entry) ->
  (slot : Nat) -> (root : name) -> (component : Component key value world error) ->
  (0 actual : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just (S (S slot))) ->
  (0 born : nativeActionAt slot trace = Just (OInsert root Root component)) -> Void
phasePenultimateRootContradiction phase slot root component actual born =
  nativeOwnedSpanExcludesRoot (phasePrefix phase) (phaseExtended phase) (phaseSuffix phase) slot root component
    (phaseStartsByPenultimate phase slot actual)
    (replace {p = LT slot} (sym (phasePhysicalEnd phase (S (S slot)) actual))
      (lteSuccRight (reflexive {x = S slot})))
    (trans (cong (nativeActionAt slot) (phaseGlobalSplit phase)) born)
