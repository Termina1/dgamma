module DGamma.CP5L3R60ForwardNotNeutral

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60NeutralCheck
import Decidable.Equality

%default total
%unbound_implicits off

||| A represented original success cannot be lost in a neutral plan edge.
||| In particular the guarded Finish case reads a nonempty native program.
public export
0 l3r60ForwardNotNeutral :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48NativeYield nameEq keyEq actor edge component view step rest undo -> l3r60NeutralCheck edge = False
l3r60ForwardNotNeutral native = rewrite nativeEdgeExact native in
  case nativeDestination native of
    Left (_, finish, _) => rewrite finish in rewrite nativeSource native in Refl
    Right (_ ** _ ** (_, iterates, _)) => rewrite iterates in Refl
