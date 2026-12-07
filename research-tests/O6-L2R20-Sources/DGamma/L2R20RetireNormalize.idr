module DGamma.L2R20RetireNormalize

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5CurrentCut
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireProgress
import DGamma.L2R20RetireScans
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| All structural phases of one actual checked trail. No scan-acceptance
||| predicate is substituted for the native interval inhabitants.
public export
RetireSchedulePhaseFamily : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  DecEq name -> DecEq key -> DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace -> Type
RetireSchedulePhaseFamily {name} {key} {world} {error} {value} nameEq keyEq trail =
  (item : RootCatalogEntry name key world error value) ->
  (0 member : Elem item (scanRootCatalog 0 trail)) ->
  (0 forced : ForcedOnTrace nameEq keyEq trail (catalogOrdinal item)) ->
  ForcedRootPhase name key world error value nameEq keyEq trail item

||| A finite path of actual adjacent native moves. Every vertex owns its
||| full phase family; the next vertex is literally the next step's source.
||| Length is structural, not an accessibility or distance-zero assertion.
public export
data RetirePhasePath : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> Nat ->
  {initial, firstEnd, lastEnd : SystemState name key value world error} ->
  {first : Transitions initial firstEnd} -> {last : Transitions initial lastEnd} ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value first ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value last -> Type where
  RetirePathAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
    (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
    (0 phases : RetireSchedulePhaseFamily nameEq keyEq trail) -> RetirePhasePath nameEq keyEq 0 trail trail
  RetirePathAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {n : Nat} ->
    {initial, oldEnd, middleEnd, finalState : SystemState name key value world error} ->
    {oldTrace : Transitions initial oldEnd} -> {middleTrace : Transitions initial middleEnd} -> {endTrace : Transitions initial finalState} ->
    {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
    {middleTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value middleTrace} ->
    {endTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value endTrace} ->
    (0 passage : NativeRootPassage name key world error value oldTrace middleTrace) ->
    (0 external : SameExternalOrchestration nameEq oldTrace middleTrace) ->
    (0 endpoint : RegistryExtensional name key world error value nameEq oldEnd middleEnd) ->
    (0 phases : RetireSchedulePhaseFamily nameEq keyEq oldTrail) ->
    (later : RetirePhasePath nameEq keyEq n middleTrail endTrail) -> RetirePhasePath nameEq keyEq (S n) oldTrail endTrail
