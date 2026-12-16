module DGamma.CP5L3R52OriginalEndpointProvider

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R52OriginalPayload
import DGamma.CP5L3R52QuietProviderSelection
import DGamma.CP5L3R52ViewLookupAt
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Endpoint provider selected by the original committed view, with actual
||| successful value, Active row, and declared key. No offset is needed.
public export
0 l3r52OriginalEndpointProvider :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True -> quiet @{nameEq} @{keyEq} last = True ->
  (wanted : key) -> (position : Elem wanted (dependencies (componentDependencies component))) ->
  (provided : value wanted **
    snapshot : StableProviderValue name key world error value nameEq keyEq (l3r52ViewProviderAt view position) wanted provided last **
    ( providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry last) = Just (l3r52ViewProviderAt view position),
      isActive (fiberLifecycle (stableValueFiber snapshot)) = True,
      Elem wanted (dependencies (componentProvisions (fiberComponent (stableValueFiber snapshot)))) ))
l3r52OriginalEndpointProvider {nameEq} {keyEq} {last} {component} {view} body aligned valid quietEnd wanted position =
  case l3r52OriginalPayload body aligned valid wanted (l3r52ViewProviderAt view position)
    (l3r52ViewLookupAt keyEq view (uniqueDependencies (componentDependencies component)) position) of
      (provided ** (_, native)) =>
        (provided ** finalProviderSnapshot native ** l3r52QuietProviderSelection nameEq keyEq last quietEnd
          (finalProviderWellFormed native) (l3r52ViewProviderAt view position) wanted (finalProviderSnapshot native))
