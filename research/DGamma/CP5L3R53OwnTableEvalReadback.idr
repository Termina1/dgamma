module DGamma.CP5L3R53OwnTableEvalReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R53EvaluateOwnTable
import DGamma.CP5L3R53OwnTableRun
import Decidable.Equality

%default total
%unbound_implicits off

||| Collect the observed ambient at each forward evaluation, proving the
||| exact owned table computed by those captures.
public export
0 l3r53OwnTableEvalReadback :
  {key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {component : Component key value world error} ->
  {capability : DepValues key value (dependencies (componentDependencies component))} ->
  {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {input, finalTable : CoeffectContext key value} ->
  L3R53OwnTableRun keyEq component capability program input finalTable ->
  (captures : List world ** l3r53EvaluateOwnTable keyEq component capability program captures input = Just finalTable)
l3r53OwnTableEvalReadback (L3R53OwnDone _ _ _) = ([] ** Refl)
l3r53OwnTableEvalReadback (L3R53OwnStep _ _ _ ambient _ _ ran remaining) =
  case l3r53OwnTableEvalReadback remaining of
    (captures ** exact) => ((ambient :: captures) ** rewrite ran in exact)
