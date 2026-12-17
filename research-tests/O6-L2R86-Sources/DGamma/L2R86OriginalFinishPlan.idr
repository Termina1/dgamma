module DGamma.L2R86OriginalFinishPlan

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R71FinishPlan
import DGamma.L2R71NativeFinishPlan
import DGamma.L2R78OpenedBeginRow

%default total
%unbound_implicits off

||| One original native plan, read from the row actually opened by the
||| original checked Begin and the original checked LFinishTag equation.
export
0 originalFinishPlan : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (packet : CoreNativePacket states) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String **
    (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 2 (registry (states 2)) = Just row,
     FinishPlan (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (worldState (states 2))
       (registry (states 2)) row (states 3)))
originalFinishPlan states packet = inspect (states 2) (openedBeginRow (states 1) (states 2) (beginEdge packet)) (finishEdge packet)
  where
    0 inspect : (opened : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries} 2 (registry opened) = Just row) ->
      (0 check : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) opened = Just (LFinishTag, states 3)) ->
      (row : Fiber Nat Bool (\_ => Unit) Unit String **
        (lookupFiber @{fst fixtureDictionaries} 2 (registry opened) = Just row,
         FinishPlan (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (worldState opened) (registry opened) row (states 3)))
    inspect (MkSystemState ambient cells) (row ** found) check = (row ** (found,
      nativeFinishPlan (fst fixtureDictionaries) (snd fixtureDictionaries) 2 ambient cells row (states 3) found check))
