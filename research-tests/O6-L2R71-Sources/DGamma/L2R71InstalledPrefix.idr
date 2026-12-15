module DGamma.L2R71InstalledPrefix

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Restrict installation evidence to the exact native prefix. Its last
||| state is observed from the original installed suffix's starting point.
export
0 installedPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {a, b, c : SystemState name key value world error} ->
  (lead : Transitions a b) -> (tail : Transitions b c) ->
  (0 actual : InstalledTrace name key world error value ne ke actor (appendTransitions lead tail)) ->
  InstalledTrace name key world error value ne ke actor lead
installedPrefix NoTransitions tail actual = InstalledEnd (installedTraceStart actual)
installedPrefix (MoreTransitions _ rest) tail (InstalledStep action tag checked _ start later) =
  InstalledStep action tag checked rest start (installedPrefix rest tail later)
