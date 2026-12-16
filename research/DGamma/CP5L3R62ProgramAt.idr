module DGamma.CP5L3R62ProgramAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Lands
import Data.List
import Data.List.Quantifiers

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           {first, last : SystemState name key value world error} {whole : Transitions first last}
           (component : Component key value world error)
           (selected : List (L3R61Forward whole))
  ||| Relate the exact physical row to its stored undo and remaining program.
  ||| Unloading no longer exposes the residual; keep the prior split only
  ||| as history, never as a read of an Unloading field.
  public export
  data L3R62ProgramAt :
    (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
    Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component) -> Type where
    L3R62Reloading :
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {view : View name (dependencies (componentDependencies component))} ->
      {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      (0 consumed : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
      (0 program : componentProgram component = consumed ++ remaining) -> (0 count : length selected = length consumed) ->
      (0 running : All (\letter => l3r61Lands letter = False) selected) -> L3R62ProgramAt undo (Reloading remaining undo view)
    L3R62Active :
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {view : View name (dependencies (componentDependencies component))} ->
      (0 count : length selected = length (componentProgram component)) -> L3R62ProgramAt undo (Active undo view)
    L3R62Unloading :
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {view : View name (dependencies (componentDependencies component))} -> {outcome : Maybe error} ->
      (0 consumed, residual : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
      (0 program : componentProgram component = consumed ++ residual) -> (0 count : length selected = length consumed) ->
      L3R62ProgramAt undo (Unloading undo view outcome)
