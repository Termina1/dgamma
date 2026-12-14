module DGamma.L2R62NativePairExchangeDebt

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import DGamma.L2R62ReadThreePhysicalPairs
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R62NativeLifecycleOwnersAppend
import DGamma.L2R62ThreeNativeLifeWord
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62AdjacentLifePairsDebt

%default total
%unbound_implicits off

||| Global debt accounting for the two complete native tapes, including
||| every lifecycle action in the literal common prefix and leading pair.
||| The chosen relation directs the move; no claim about forced-root
||| availability distance is made by this different, lifecycle measure.
export
0 nativePairExchangeDebt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (bad : name -> name -> Bool) ->
  {0 first, cut, oldEnd, newEnd : SystemState name key value world error} -> {lead, a, b : name} ->
  (past : Transitions first cut) ->
  (old : EmptyLeafLife ne ke [lead,a,b] cut oldEnd) -> (new : EmptyLeafLife ne ke [lead,b,a] cut newEnd) ->
  (0 inverted : bad a b = True) -> (0 ordered : bad b a = False) ->
  lifeOrderDebt bad (nativeLifecycleOwners (appendTransitions past (leafLifeTrace ne ke old))) =
    S (S (S (S (lifeOrderDebt bad (nativeLifecycleOwners (appendTransitions past (leafLifeTrace ne ke new)))))))
nativePairExchangeDebt ne ke bad {lead} {a} {b} past old new inverted ordered =
  trans (cong (lifeOrderDebt bad) oldWord) (trans accounted (cong (\n => S (S (S (S n))))
    (cong (lifeOrderDebt bad) (sym newWord))))
  where
    0 oldWord : nativeLifecycleOwners (appendTransitions past (leafLifeTrace ne ke old)) =
      (nativeLifecycleOwners past ++ [lead,lead]) ++ [a,a,b,b]
    oldWord = trans (nativeLifecycleOwnersAppend past (leafLifeTrace ne ke old))
      (trans (cong (nativeLifecycleOwners past ++) (threeNativeLifeWord (readThreePhysicalPairs ne ke old)))
        (appendAssociative (nativeLifecycleOwners past) [lead,lead] [a,a,b,b]))

    0 newWord : nativeLifecycleOwners (appendTransitions past (leafLifeTrace ne ke new)) =
      (nativeLifecycleOwners past ++ [lead,lead]) ++ [b,b,a,a]
    newWord = trans (nativeLifecycleOwnersAppend past (leafLifeTrace ne ke new))
      (trans (cong (nativeLifecycleOwners past ++) (threeNativeLifeWord (readThreePhysicalPairs ne ke new)))
        (appendAssociative (nativeLifecycleOwners past) [lead,lead] [b,b,a,a]))

    0 accounted : lifeOrderDebt bad ((nativeLifecycleOwners past ++ [lead,lead]) ++ [a,a,b,b]) =
      S (S (S (S (lifeOrderDebt bad ((nativeLifecycleOwners past ++ [lead,lead]) ++ [b,b,a,a])))))
    accounted = adjacentLifePairsDebt bad (nativeLifecycleOwners past ++ [lead,lead]) a b [] inverted ordered
