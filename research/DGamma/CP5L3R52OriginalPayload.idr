module DGamma.CP5L3R52OriginalPayload

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R52InstalledPayload
import DGamma.CP5L3R52OpenedAligned
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Unilateral successful payload throughout the actual installed suffix
||| after the consumer's last checked Begin.
public export
0 l3r52OriginalPayload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  (wanted : key) -> (provider : name) ->
  viewLookup @{keyEq} wanted (dependencies (componentDependencies component)) view = Just provider ->
  (provided : value wanted **
    ( ConsumerResolutionConstant name key world error value nameEq keyEq actor wanted provider
        (traceAfterLastOpening (nativeOpening body)),
      ProviderValueTraceResult name key world error value nameEq keyEq provider wanted provided
        (traceAfterLastOpening (nativeOpening body)) ))
l3r52OriginalPayload {nameEq} {keyEq} {actor} {component} {parent} {view} body aligned valid wanted provider picked =
  case l3r52OpenedAligned nameEq keyEq (nativeOpening body) aligned valid of
    (suffixAligned, openedValid) =>
      l3r52InstalledPayload nameEq keyEq actor (traceAfterLastOpening (nativeOpening body))
        suffixAligned (afterOpeningInstalled (nativeOpening body)) openedValid (viewProviders view)
        (MkCommittedSnapshot (MkFiber component parent False (nativeSeedTable body)
          (Reloading (componentProgram component) id view)) (nativeOpeningLookup body) view Refl Refl)
        wanted provider picked
