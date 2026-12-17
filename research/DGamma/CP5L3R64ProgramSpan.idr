module DGamma.CP5L3R64ProgramSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
           {first, last : SystemState name key value world error} {whole : Transitions first last}
           (component : Component key value world error)
  ||| The successful matched heads of one actor, in order, from the
  ||| indicated program to its residual. Each constructor keeps the
  ||| actual callback observations and the entire native letter.
  public export
  data L3R64ProgramSpan :
    List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    List (L3R61Forward whole) -> Type where
    L3R64ProgramEnd :
      {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      L3R64ProgramSpan remaining remaining []
    L3R64ProgramHead :
      {view : View name (dependencies (componentDependencies component))} ->
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {rest, remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {letters : List (L3R61Forward whole)} ->
      (located : LocatedActionOccurrence (LAdvance actor) whole) ->
      (native : L3R48NativeYield nameEq keyEq actor (locatedTransition located) component view step rest undo) ->
      (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)) ->
      L3R64ProgramSpan rest remaining letters ->
      L3R64ProgramSpan (step :: rest) remaining
        (MkL3R61Forward nameEq keyEq actor component view step rest located undo
          (L3R61Matched nameEq keyEq actor located component view step rest undo native) stamp :: letters)
