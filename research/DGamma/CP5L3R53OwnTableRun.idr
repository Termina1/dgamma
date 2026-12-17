module DGamma.CP5L3R53OwnTableRun

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

parameters {key, world, error : Type} {value : key -> Type}
           (keyEq : DecEq key) (component : Component key value world error)
           (capability : DepValues key value (dependencies (componentDependencies component)))
  ||| The forward own-table computation extracted from an installed actor.
  ||| A step retains the actual ambient input and the actual successful run;
  ||| the table given to the next step is this step's own result.
  public export
  data L3R53OwnTableRun :
    List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    CoeffectContext key value -> CoeffectContext key value -> Type where
    L3R53OwnDone : {context : CoeffectContext key value} -> L3R53OwnTableRun [] context context
    L3R53OwnStep :
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {input, finalTable : CoeffectContext key value} ->
      (ambient : world) -> (output : LocalState key value world (componentProvisions component)) ->
      (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
      (0 ran : runStepEffect step capability
        (MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) input)) = Right (output, undo)) ->
      L3R53OwnTableRun rest (ownedValues (localTable output)) finalTable ->
      L3R53OwnTableRun (step :: rest) input finalTable
