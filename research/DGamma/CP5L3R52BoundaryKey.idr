module DGamma.CP5L3R52BoundaryKey

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.CP5L3R52BoundaryTail
import DGamma.CP5L3R52OriginalPayload
import DGamma.CP5L3R52PayloadAtCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The value at an actual R51 boundary and the endpoint snapshot are
||| observations of one and the same successful committed provider lookup.
public export
0 l3r52BoundaryKey :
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
  (wanted : key) -> (provider : name) ->
  viewLookup @{keyEq} wanted (dependencies (componentDependencies component)) view = Just provider ->
  (provided : value wanted **
    ( providerValueAt @{nameEq} @{keyEq} provider wanted (originalAnchor (l3r51OriginalSpanAtOffset body position)) = Just provided,
      StableProviderValue name key world error value nameEq keyEq provider wanted provided last ))
l3r52BoundaryKey {name} {key} {world} {error} {value} {nameEq} {keyEq} body position aligned valid wanted provider picked =
  case l3r52OriginalPayload body aligned valid wanted provider picked of
    (provided ** (_, native)) =>
      case l3r52BoundaryTail (nativeOpening body)
        (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))
        (l3r51OriginalSpanAtOffset body position) of
          (following ** cut) =>
            (provided **
              ( l3r52PayloadAtCut (fromActualOpening (l3r51OriginalSpanAtOffset body position)) following
                  (replace {p = ProviderValueConstant name key world error value nameEq keyEq provider wanted provided}
                    (sym cut) (providerTraceValues native)),
                finalProviderSnapshot native ))
