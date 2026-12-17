module DGamma.CP5L3R61NativeAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60LandingCapture
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
           {before, afterState : SystemState name key value world error}
           (tag : RuleTag)
           (checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState))
           (component : Component key value world error) (parent : Parent name) (bit : Bool)
           (table : OwnedTable key value (componentProvisions component))
           (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))
           (view : View name (dependencies (componentDependencies component)))
           (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)))
  ||| Native per-actor Advance read: only the matched and landing constructors
  ||| contain a captured head, and their native equations use this exact edge.
  public export
  data L3R61NativeAdvance : Type where
    L3R61EmptyFinish :
      (0 empty : remaining = []) -> (0 rule : tag = LFinishTag) ->
      (0 found : lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Active undo view))) ->
      L3R61NativeAdvance
    L3R61EmptyDivert :
      (0 empty : remaining = []) -> (0 rule : tag = LDivertTag) ->
      (0 found : lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Unloading undo view Nothing))) ->
      L3R61NativeAdvance
    L3R61Raised :
      (0 rule : tag = LRaiseTag) -> (failure : error) ->
      (0 found : lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Unloading undo view (Just failure)))) ->
      L3R61NativeAdvance
    L3R61AdvanceMatched :
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      (0 headProgram : remaining = step :: rest) ->
      L3R48NativeYield nameEq keyEq actor (Fired {before} {afterState} nameEq keyEq (LAdvance actor) tag checked) component view step rest undo ->
      L3R61NativeAdvance
    L3R61AdvanceLanded :
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      (0 headProgram : remaining = step :: rest) ->
      (native : L3R60LandingCapture nameEq keyEq actor before afterState component parent bit table undo view step rest) ->
      (0 edge : Fired {before} {afterState} nameEq keyEq (LAdvance actor) tag checked =
        Fired {before} {afterState} nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) ->
      L3R61NativeAdvance
