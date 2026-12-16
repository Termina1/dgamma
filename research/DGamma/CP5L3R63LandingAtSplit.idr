module DGamma.CP5L3R63LandingAtSplit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60ReadLandingAdvance
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62LandingInventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On a nonempty Reloading row, this checked Divert is a successful
||| landing and appends its actual callback letter at the full-tape split.
public export
0 l3r63LandingAtSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LDivertTag, afterState)) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LDivertTag checked) remaining) = whole) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (0 found : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading (step :: rest) undo view))) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  (nextWord : List (L3R61Forward whole) ** L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LDivertTag checked) NoTransitions)) nextWord)
l3r63LandingAtSplit nameEq keyEq actor {before} {afterState} physical checked remaining split
    component parent bit table undo view step rest found previous =
  case l3r62LandingInventory nameEq keyEq actor
      (MkLocatedActionOccurrence before afterState physical (Fired nameEq keyEq (LAdvance actor) LDivertTag checked) remaining Refl split)
      onPhysicalEdge Refl previous of
    (_ ** advanced) => (_ ** advanced)
  where
    0 readNative : L3R60LandingCapture nameEq keyEq actor before afterState component parent bit table undo view step rest
    readNative = l3r60ReadLandingAdvance nameEq keyEq actor before afterState component parent bit table undo view step rest found checked

    0 onPhysicalEdge : L3R60LandingCapture nameEq keyEq actor before afterState component parent bit table undo view step rest
    onPhysicalEdge = MkL3R60LandingCapture checked (landingSource readNative) (landingYield readNative)
      (landingMiss readNative) (landingDestination readNative) (landingAmbient readNative)
