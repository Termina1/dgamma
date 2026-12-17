module DGamma.R259ActivationFacts

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R259ActivationKind

%default total
%unbound_implicits off

public export
0 r259ActivationFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} -> (edge : Transition before afterState) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> R259ActivationKind request tag ->
  transitionAction edge = request -> transitionTag edge = tag ->
  (PaperActivationStep edge, isLifecycleAction (transitionAction edge) = True)
r259ActivationFacts edge (R259Begin _) label rule = (PaperBeginStep label rule, cong isLifecycleAction label)
r259ActivationFacts edge (R259Iter _) label rule = (PaperIterStep label rule, cong isLifecycleAction label)
r259ActivationFacts edge (R259Finish _) label rule = (PaperFinishStep label rule, cong isLifecycleAction label)
