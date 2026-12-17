module DGamma.R259ActivationKind

import DGamma.Calculus

%default total
%unbound_implicits off

||| Only the three paper activation rules, indexing both the runtime request
||| and the actual rule selected by the checked evaluator.
public export
data R259ActivationKind : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> RuleTag -> Type where
  R259Begin : {name, key, world, error : Type} -> {value : key -> Type} ->
    (actor : name) -> R259ActivationKind {name} {key} {world} {error} {value} (LBegin actor) LBeginTag
  R259Iter : {name, key, world, error : Type} -> {value : key -> Type} ->
    (actor : name) -> R259ActivationKind {name} {key} {world} {error} {value} (LAdvance actor) LIterTag
  R259Finish : {name, key, world, error : Type} -> {value : key -> Type} ->
    (actor : name) -> R259ActivationKind {name} {key} {world} {error} {value} (LAdvance actor) LFinishTag
