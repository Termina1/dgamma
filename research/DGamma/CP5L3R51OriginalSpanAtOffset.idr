module DGamma.CP5L3R51OriginalSpanAtOffset

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R51LiftOriginalSpan
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51ReadSpineSpan
import DGamma.CP5L3R51StampedPrefixReadback
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce (not assume) the earlier cut and classified physical frames
||| ending at this exact lifted, generation-stamped original yield.
public export
0 l3r51OriginalSpanAtOffset :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {offset : Nat} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
  L3R51OriginalSpan component view (nativeOpening body)
    (beforeActionOccurrence (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))) offset
l3r51OriginalSpanAtOffset {name} {key} {world} {error} {value} {initial} {component} {view} {offset} body position =
  replace {p = packet} (sym (l3r51StampedPrefixReadback body position))
    (l3r51LiftOriginalSpan (nativeOpening body) (l3r51ReadSpineSpan (originalUndoSpine body) position))
  where
    0 packet : (cut : SystemState name key value world error ** Transitions initial cut) -> Type
    packet (_ ** observed) = L3R51OriginalSpan component view (nativeOpening body) observed offset
