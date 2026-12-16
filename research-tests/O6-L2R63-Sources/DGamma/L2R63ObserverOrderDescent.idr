module DGamma.L2R63ObserverOrderDescent

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R21DependentProgram
import DGamma.L2R23ChainWord
import DGamma.L2R24SingletonFinish
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R63ReadyRootPriority
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverR24Finish
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape
import DGamma.L2R63ObserverTapes
import DGamma.L2R63ObserverMiddleTape
import DGamma.L2R63ObserverOrderCounts
import DGamma.L2R63ScheduleLexLess
import DGamma.L2R63NativeScheduleRank

%default total
%unbound_implicits off

||| Genuine lexical descents on all three reached tapes, under ANY policy
||| on lifecycle owners. The primary words are literally tied, so only
||| available-root priority decreases (2 -> 1 -> 0 and directly 2 -> 0).
export
0 observerOrderDescent : (lifePriority : Nat -> Nat -> Bool) -> (ran : ObserverEffectRun) ->
  (ScheduleLexLess (nativeScheduleRank lifePriority (observerMiddleTape ran)) (nativeScheduleRank lifePriority (fst (observerTapes ran))),
   ScheduleLexLess (nativeScheduleRank lifePriority (snd (observerTapes ran))) (nativeScheduleRank lifePriority (observerMiddleTape ran)),
   ScheduleLexLess (nativeScheduleRank lifePriority (snd (observerTapes ran))) (nativeScheduleRank lifePriority (fst (observerTapes ran))))
observerOrderDescent lifePriority ran = case observerOrderCounts ran of
  (leftLife, middleLife, rightLife, leftDebt, middleDebt, rightDebt) =>
    (compareTied (cong (lifeOrderDebt lifePriority) (trans middleLife (sym leftLife))) middleDebt leftDebt (LTESucc (LTESucc LTEZero)),
     compareTied (cong (lifeOrderDebt lifePriority) (trans rightLife (sym middleLife))) rightDebt middleDebt (LTESucc LTEZero),
     compareTied (cong (lifeOrderDebt lifePriority) (trans rightLife (sym leftLife))) rightDebt leftDebt (LTESucc LTEZero))
  where
    0 compareTied : {0 newLife, oldLife, newRoot, oldRoot, n, m : Nat} ->
      (0 tied : newLife = oldLife) -> (0 afterRead : newRoot = n) -> (0 beforeRead : oldRoot = m) -> (0 decrease : LT n m) ->
      ScheduleLexLess (newLife, newRoot) (oldLife, oldRoot)
    compareTied {oldRoot} {n} tied afterRead beforeRead decrease = LessRootDebt tied
      (replace {p = \v => LT v oldRoot} (sym afterRead) (replace {p = LT n} (sym beforeRead) decrease))
