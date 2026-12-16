module DGamma.CP5L3R60LandingNotNeutral

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60NeutralCheck
import Decidable.Equality

%default total
%unbound_implicits off

||| The supported prefix inventory cannot silently consume an effectful
||| landing as a neutral frame, even when its ambient happens not to change.
public export
0 l3r60LandingNotNeutral :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {before, afterState : SystemState name key value world error} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (native : L3R60LandingCapture nameEq keyEq actor before afterState component parent bit table priorUndo view step rest) ->
  l3r60NeutralCheck (Fired {before} {afterState} nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) = False
l3r60LandingNotNeutral native = rewrite landingSource native in Refl
