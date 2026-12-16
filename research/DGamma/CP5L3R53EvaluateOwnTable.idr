module DGamma.CP5L3R53EvaluateOwnTable

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Replay the actor's table computation at one captured ambient per stage.
||| No foreign table, inverse application or final table is an input.
public export
l3r53EvaluateOwnTable :
  {key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (component : Component key value world error) ->
  DepValues key value (dependencies (componentDependencies component)) ->
  List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  List world -> CoeffectContext key value -> Maybe (CoeffectContext key value)
l3r53EvaluateOwnTable keyEq component capability [] [] input = Just input
l3r53EvaluateOwnTable keyEq component capability [] (_ :: _) input = Nothing
l3r53EvaluateOwnTable keyEq component capability (_ :: _) [] input = Nothing
l3r53EvaluateOwnTable keyEq component capability (step :: rest) (ambient :: captures) input =
  case runStepEffect step capability
    (MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) input)) of
      Left _ => Nothing
      Right (output, _) => l3r53EvaluateOwnTable keyEq component capability rest captures (ownedValues (localTable output))
