module DGamma.L2R62ReadThreePhysicalPairs

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import DGamma.L2R62ThreePhysicalPairs

%default total
%unbound_implicits off

||| Read the checked native telescope itself. The three pairs are not
||| replayed or obtained from endpoint comparison.
export
0 readThreePhysicalPairs : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 a, b, c : name} ->
  {0 first, end : SystemState name key value world error} ->
  (life : EmptyLeafLife ne ke [a,b,c] first end) ->
  ThreePhysicalPairs ne ke a b c (leafLifeTrace ne ke life)
readThreePhysicalPairs ne ke
  (LeafLifeThen {opened = o1} {finished = f1} a b1 e1
    (LeafLifeThen {opened = o2} {finished = f2} b b2 e2
      (LeafLifeThen {opened = o3} c b3 e3 LeafLifeDone))) =
  MkThreePhysicalPairs o1 f1 o2 f2 o3 b1 e1 b2 e2 b3 e3 Refl
