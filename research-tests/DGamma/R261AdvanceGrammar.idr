module DGamma.R261AdvanceGrammar

import DGamma.Calculus
import DGamma.R259ActivationWord
import DGamma.R261AdvancePrefix

%default total
%unbound_implicits off

public export
0 r261AdvanceGrammar : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, final : SystemState name key value world error} ->
  {body : Transitions first final} -> {word : List (Action name key value world error, RuleTag)} ->
  R261AdvancePrefix owner body word -> R259ActivationWord owner True word
r261AdvanceGrammar (R261PrefixFinish _ _ _ _) = R259WordFinish
r261AdvanceGrammar (R261PrefixIter _ _ _ _ later) = R259WordIter (r261AdvanceGrammar later)
