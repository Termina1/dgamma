module DGamma.CP5L3R61CaptureInstalled

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R61Capture
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native success witnesses installation at its exact checked source.
public export
0 l3r61CaptureInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {located : LocatedActionOccurrence (LAdvance actor) whole} ->
  L3R61Capture nameEq keyEq actor located component view step rest undo ->
  installedAt @{nameEq} actor (actionBeforeState located) = True
l3r61CaptureInstalled {nameEq} {actor} {component} {view} {step} {rest} {undo} {located}
    (L3R61Matched _ _ _ _ _ _ _ _ _ native) =
  installedAtFound nameEq actor (actionBeforeState located)
    (MkFiber component (nativeParent native) (nativeBit native) (nativeTable native) (Reloading (step :: rest) undo view))
    (nativeSource native)
l3r61CaptureInstalled {nameEq} {actor} {component} {view} {step} {rest} {undo} {located}
    (L3R61Landing _ _ _ _ _ _ _ _ _ {parent} {bit} {table} native _) =
  installedAtFound nameEq actor (actionBeforeState located)
    (MkFiber component parent bit table (Reloading (step :: rest) undo view)) (landingSource native)
