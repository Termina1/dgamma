module DGamma.R258ClassifyBlockHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258BodyHead
import DGamma.R258ClassifyBodyHead
import Decidable.Equality

%default total
%unbound_implicits off

||| The classifier runs on the actual located block's own actor grammar.
||| It does not choose an alternative core or look at a global label word.
public export
0 r258ClassifyBlockHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  R258BodyHead nameEq owner (blockBody block)
r258ClassifyBlockHead block = r258ClassifyBodyHead (blockActorOnly block)
