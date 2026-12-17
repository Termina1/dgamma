module DGamma.CP5L3R64ProgramWord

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
  ||| A program span with the literal letter equation in a field. In the
  ||| nonempty case the source head and residual are those of the native
  ||| decision, not a new program postulated for the comparison.
  public export
  data L3R64ProgramWord :
    List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    List (L3R61Forward whole) -> Type where
    L3R64WordEnd :
      {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      L3R64ProgramWord remaining remaining []
    L3R64WordHead :
      {view : View name (dependencies (componentDependencies component))} ->
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {rest, remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {head : L3R61Forward whole} -> {letters : List (L3R61Forward whole)} ->
      (located : LocatedActionOccurrence (LAdvance actor) whole) ->
      (native : L3R48NativeYield nameEq keyEq actor (locatedTransition located) component view step rest undo) ->
      (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)) ->
      (0 exact : head = MkL3R61Forward nameEq keyEq actor component view step rest located undo
        (L3R61Matched nameEq keyEq actor located component view step rest undo native) stamp) ->
      L3R64ProgramWord rest remaining letters -> L3R64ProgramWord (step :: rest) remaining (head :: letters)
