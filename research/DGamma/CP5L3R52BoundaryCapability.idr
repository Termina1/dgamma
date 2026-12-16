module DGamma.CP5L3R52BoundaryCapability

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.CP5L3R52BoundaryKey
import DGamma.CP5L3R52ResolveSuccessfulEntries
import DGamma.CP5L3R52ViewLookupAt
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the entire successful capability at the computed prior R51 cut
||| and the original endpoint, with the same literal committed view.
public export
0 l3r52BoundaryCapability :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {offset : Nat} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  (capability : DepValues key value (dependencies (componentDependencies component)) **
    ( resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view
        (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset body position))) = Just capability,
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry last) = Just capability ))
l3r52BoundaryCapability {nameEq} {keyEq} {last} {component} {view} body position aligned valid =
  case l3r52ResolveSuccessfulEntries nameEq keyEq (dependencies (componentDependencies component))
    (originalAnchor (l3r51OriginalSpanAtOffset body position)) last view view
    (\wanted, index =>
      case l3r52BoundaryKey body position aligned valid wanted (l3r52ViewProviderAt view index)
        (l3r52ViewLookupAt keyEq view (uniqueDependencies (componentDependencies component)) index) of
          (provided ** (prior, endpoint)) => (provided ** (prior, stableValuePresent endpoint))) of
    (capability ** (boundary, endpoint)) =>
      (capability ** (trans (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view
        (originalAnchor (l3r51OriginalSpanAtOffset body position))) boundary, endpoint))
