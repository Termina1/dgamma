module DGamma.CP5L3R61RunUnique

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61Run
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Determinism of an exact word at the exact same input. It never asserts
||| anything about equality of inputs from equality of outputs.
public export
0 l3r61RunUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {word : List (L3R61Forward whole)} -> {source, left, right : EffectState name key value world} ->
  L3R61Run whole word source left -> L3R61Run whole word source right -> left = right
l3r61RunUnique L3R61Nil L3R61Nil = Refl
l3r61RunUnique (L3R61Cons head ranL tailL) (L3R61Cons _ ranR tailR) =
  case justInjective (trans (sym ranL) ranR) of
    Refl => l3r61RunUnique tailL tailR
