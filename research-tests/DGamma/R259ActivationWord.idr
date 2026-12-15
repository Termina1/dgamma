module DGamma.R259ActivationWord

import DGamma.Calculus

%default total
%unbound_implicits off

||| False means a Begin is still needed; True means an open activation
||| may iterate zero or more times and must finish. No extra cell is licensed.
public export
data R259ActivationWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (actor : name) -> Bool -> List (Action name key value world error, RuleTag) -> Type where
  R259WordBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> {rest : List (Action name key value world error, RuleTag)} ->
    R259ActivationWord actor True rest -> R259ActivationWord actor False ((LBegin actor, LBeginTag) :: rest)
  R259WordIter : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> {rest : List (Action name key value world error, RuleTag)} ->
    R259ActivationWord actor True rest -> R259ActivationWord actor True ((LAdvance actor, LIterTag) :: rest)
  R259WordFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> R259ActivationWord {name} {key} {world} {error} {value} actor True [(LAdvance actor, LFinishTag)]
