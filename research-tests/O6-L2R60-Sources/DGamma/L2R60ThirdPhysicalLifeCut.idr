module DGamma.L2R60ThirdPhysicalLifeCut

import Data.DPair
import Data.List
import Data.List.Elem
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

||| On a checked three-life suffix, the third actor's actual opening is
||| preceded by exactly four physical transitions. This counts native
||| Begin/Finish checks, not just elements of the roster index.
export
0 thirdLifeCutAtFour : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 one, two, three : name} ->
  {0 start, end : SystemState name key value world error} ->
  (run : EmptyLeafLife ne ke [one,two,three] start end) ->
  (cut : PhysicalLifeCut ne ke three (leafLifeTrace ne ke run) ** transitionCount (lifeBefore cut) = 4)
thirdLifeCutAtFour ne ke
  (LeafLifeThen first beganFirst finishedFirst (LeafLifeThen second beganSecond finishedSecond
    (LeafLifeThen third beganThird finishedThird trailing))) =
  (locatePhysicalLifeCut ne ke (LeafLifeThen first beganFirst finishedFirst
    (LeafLifeThen second beganSecond finishedSecond (LeafLifeThen third beganThird finishedThird trailing)))
    (There (There Here)) ** Refl)
