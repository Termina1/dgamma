module DGamma.CP5L3R48UnloadingPersists

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48UnloadingHop
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Persistence is structural on this installed suffix, not a phase
||| assumption or a statement about independently selected schedules.
public export
0 l3r48UnloadingPersists :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} ->
  InstalledTrace name key world error value nameEq keyEq actor tape ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) -> (outcome : Maybe error) ->
  lookupFiber @{nameEq} actor (registry first) = Just (MkFiber component parent bit table (Unloading undo view outcome)) ->
  unloadingEndpoint @{nameEq} actor finalState = True
l3r48UnloadingPersists nameEq keyEq actor (InstalledEnd _) component parent bit table undo view outcome found =
  rewrite found in Refl
l3r48UnloadingPersists nameEq keyEq actor (InstalledStep {first} {middle} action tag checked _ source later)
    component parent bit table undo view outcome found =
  case l3r48UnloadingHop nameEq keyEq actor first middle action tag checked source (installedTraceStart later)
    component parent bit table undo view outcome found of
    (nextBit ** nextFound) => l3r48UnloadingPersists nameEq keyEq actor later component parent nextBit table undo view outcome nextFound
