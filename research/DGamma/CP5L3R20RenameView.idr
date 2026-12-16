module DGamma.CP5L3R20RenameView

import DGamma.Calculus
import DGamma.CP3
import Data.List

%default total
%unbound_implicits off

||| Provider observations are transported element by element, never by
||| equality of records or functions.
public export
0 l3r20RenameView : {name, key : Type} -> {deps : List key} ->
  {old, new : NameBijection name} ->
  (0 forward : (actor : name) -> renameForward old actor = renameForward new actor) ->
  {left, right : View name deps} -> ViewRelatedBy old left right -> ViewRelatedBy new left right
l3r20RenameView {name} {old} {new} forward {left} related =
  trans (sym (providers (viewProviders left))) related
  where
    0 providers : (names : List name) ->
      map (renameForward old) names = map (renameForward new) names
    providers [] = Refl
    providers (actor :: rest) = cong2 (::) (forward actor) (providers rest)
