module DGamma.L2R61TimeChildCrossing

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
import DGamma.L2R61ChildExchangeCuts
import DGamma.L2R61LocatedLifeAtOffset
import DGamma.L2R61ChildCrossingTiming

%default total
%unbound_implicits off

||| On the real 14-edge canonical base, tie each of the four physical
||| cuts to oriented actions and prove that Child3's global prefix shrinks.
export
0 timeChildCrossing : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) ->
  {0 first, cut, oldEnd, newEnd : SystemState Nat key value world error} ->
  (past : Transitions first cut) -> (0 pastCount : transitionCount past = 14) ->
  (old : EmptyLeafLife ne ke [5,4,3] cut oldEnd) -> (new : EmptyLeafLife ne ke [5,3,4] cut newEnd) ->
  ChildCrossingTiming (appendTransitions past (leafLifeTrace ne ke old)) (appendTransitions past (leafLifeTrace ne ke new))
timeChildCrossing ne ke past pastCount old new = case childExchangeCuts ne ke old new of
  (childOld ** childNew ** fourOld ** fourNew ** (oldChildN, newChildN, oldFourN, newFourN, _, _)) =>
    case locatedLifeAtOffset past childOld pastCount oldChildN of
      (oldCB ** oldCF ** (atOldCB, atOldCF)) => case locatedLifeAtOffset past childNew pastCount newChildN of
        (newCB ** newCF ** (atNewCB, atNewCF)) => case locatedLifeAtOffset past fourOld pastCount oldFourN of
          (oldFB ** oldFF ** (atOldFB, atOldFF)) => case locatedLifeAtOffset past fourNew pastCount newFourN of
            (newFB ** newFF ** (atNewFB, atNewFF)) => MkChildCrossingTiming oldCB oldCF newCB newCF oldFB oldFF newFB newFF
              atOldCB atOldCF atNewCB atNewCF atOldFB atOldFF atNewFB atNewFF (decreases atNewCB atOldCB)
  where
    0 decreases : {0 before, after : Nat} -> after = 16 -> before = 18 -> LT after before
    decreases Refl Refl = lteAddRight 17
