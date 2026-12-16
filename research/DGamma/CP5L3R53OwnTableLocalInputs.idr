module DGamma.CP5L3R53OwnTableLocalInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R53OwnTableObservation
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Residual local inputs for a native actor pair: compare the actual Begin
||| seeds and require the one-callback law only for steps in its own program.
||| This is not a requirement on the host, a full capability, or a CP3 field.
public export
0 L3R53OwnTableLocalInputs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, endL, endR : SystemState name key value world error} -> {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL -> Type
L3R53OwnTableLocalInputs {key} {world} {error} {value} {keyEq} {component} pair =
  ( ownedValues (nativeSeedTable (leftOriginalUndo pair)) = ownedValues (nativeSeedTable (rightOriginalUndo pair)),
    (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
      Elem step (componentProgram component) -> L3R53OwnTableObservation keyEq step )
