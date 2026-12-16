module DGamma.CP5L3R60RunUnique

import DGamma.Calculus
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardTransformation
import DGamma.CP5L3R60Run
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Determinism of an exact word at the exact same input. It never asserts
||| anything about equality of inputs from equality of outputs.
public export
0 l3r60RunUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {word : List (L3R60Forward whole)} -> {source, left, right : EffectState name key value world} ->
  L3R60Run whole word source left -> L3R60Run whole word source right -> left = right
l3r60RunUnique L3R60Nil L3R60Nil = Refl
l3r60RunUnique (L3R60Cons head ranL tailL) (L3R60Cons _ ranR tailR) =
  case justInjective (trans (sym ranL) ranR) of
    Refl => l3r60RunUnique tailL tailR
