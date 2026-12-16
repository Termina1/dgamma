module DGamma.CP5L3R53OwnTableRunAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R53OwnTableObservation
import DGamma.CP5L3R53OwnTableRun
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the single-callback observation law through the common own
||| program. At zero stages both sides retain exactly the same seed.
public export
0 l3r53OwnTableRunAgreement :
  {key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {component : Component key value world error} ->
  {capability : DepValues key value (dependencies (componentDependencies component))} ->
  {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {input, finalL, finalR : CoeffectContext key value} ->
  ((step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    Elem step program -> L3R53OwnTableObservation keyEq step) ->
  L3R53OwnTableRun keyEq component capability program input finalL ->
  L3R53OwnTableRun keyEq component capability program input finalR -> finalL = finalR
l3r53OwnTableRunAgreement _ (L3R53OwnDone _ _ _) (L3R53OwnDone _ _ _) = Refl
l3r53OwnTableRunAgreement {keyEq} {component} {capability} {input} {finalR} law
    (L3R53OwnStep _ _ _ {step} {rest} ambientL afterL undoL ranL tailL)
    (L3R53OwnStep _ _ _ ambientR afterR undoR ranR tailR) =
  l3r53OwnTableRunAgreement (\later, position => law later (There position)) tailL
    (replace {p = \own => L3R53OwnTableRun keyEq component capability rest own finalR}
      (sym (law step Here capability input ambientL ambientR afterL afterR undoL undoR ranL ranR)) tailR)
