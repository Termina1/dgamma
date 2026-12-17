module DGamma.L2R61SecondLifeCutAtTwo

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

||| The second real Begin/Finish pair opens after two physical transitions.
export
0 secondLifeCutAtTwo : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 first, second : name} -> {0 rest : List name} ->
  {0 start, end : SystemState name key value world error} ->
  (run : EmptyLeafLife ne ke (first :: second :: rest) start end) ->
  (cut : PhysicalLifeCut ne ke second (leafLifeTrace ne ke run) ** transitionCount (lifeBefore cut) = 2)
secondLifeCutAtTwo ne ke (LeafLifeThen first beganFirst finishedFirst (LeafLifeThen second beganSecond finishedSecond trailing)) =
  (locatePhysicalLifeCut ne ke (LeafLifeThen first beganFirst finishedFirst (LeafLifeThen second beganSecond finishedSecond trailing))
    (There Here) ** Refl)
