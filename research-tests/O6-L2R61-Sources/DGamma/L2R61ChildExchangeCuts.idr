module DGamma.L2R61ChildExchangeCuts

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R35LeafSuffix
import DGamma.L2R60PhysicalLifeCut
import DGamma.L2R60ThirdPhysicalLifeCut
import DGamma.L2R61SecondLifeCutAtTwo

%default total
%unbound_implicits off

||| Child3's reached opening moves earlier by exactly two native edges.
||| Root4 physically crosses it in the other direction. The decreasing
||| measure here is the child opening's local prefix length only.
export
0 childExchangeCuts : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> {0 cut, oldEnd, newEnd : SystemState Nat key value world error} ->
  (old : EmptyLeafLife ne ke [5,4,3] cut oldEnd) -> (new : EmptyLeafLife ne ke [5,3,4] cut newEnd) ->
  (oldChild : PhysicalLifeCut ne ke 3 (leafLifeTrace ne ke old) **
   newChild : PhysicalLifeCut ne ke 3 (leafLifeTrace ne ke new) **
   oldFour : PhysicalLifeCut ne ke 4 (leafLifeTrace ne ke old) **
   newFour : PhysicalLifeCut ne ke 4 (leafLifeTrace ne ke new) **
    (transitionCount (lifeBefore oldChild) = 4, transitionCount (lifeBefore newChild) = 2,
     transitionCount (lifeBefore oldFour) = 2, transitionCount (lifeBefore newFour) = 4,
     LT (transitionCount (lifeBefore newChild)) (transitionCount (lifeBefore oldChild)),
     LT (transitionCount (lifeBefore oldFour)) (transitionCount (lifeBefore newFour))))
childExchangeCuts ne ke old new = case thirdLifeCutAtFour ne ke old of
  (oldChild ** childOld) => case secondLifeCutAtTwo ne ke new of
    (newChild ** childNew) => case secondLifeCutAtTwo ne ke old of
      (oldFour ** fourOld) => case thirdLifeCutAtFour ne ke new of
        (newFour ** fourNew) => (oldChild ** newChild ** oldFour ** newFour **
          (childOld, childNew, fourOld, fourNew, earlier childNew childOld, earlier fourOld fourNew))
  where
    0 earlier : {0 a, b : Nat} -> a = 2 -> b = 4 -> LT a b
    earlier Refl Refl = LTESucc (LTESucc (LTESucc LTEZero))
