module DGamma.L2R61FirstLifeCutAtZero

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R35LeafSuffix
import DGamma.L2R60PhysicalLifeCut
import DGamma.L2R60LocatePhysicalLifeCut

%default total
%unbound_implicits off

||| The first reached pair's own Begin opens at the start of the suffix.
export
0 firstLifeCutAtZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 actor : name} -> {0 rest : List name} ->
  {0 start, end : SystemState name key value world error} ->
  (run : EmptyLeafLife ne ke (actor :: rest) start end) ->
  (cut : PhysicalLifeCut ne ke actor (leafLifeTrace ne ke run) ** transitionCount (lifeBefore cut) = 0)
firstLifeCutAtZero ne ke (LeafLifeThen actor began finished trailing) =
  (locatePhysicalLifeCut ne ke (LeafLifeThen actor began finished trailing) Here ** Refl)
