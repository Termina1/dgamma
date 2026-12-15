module DGamma.L2R86OriginalBeginPlan

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R85CheckedBeginOwner

%default total
%unbound_implicits off

||| Read the checked original owner and its actual Begin plan, including
||| the successful native target view. The whole inversion is erased.
export
0 originalBeginPlan : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (packet : CoreNativePacket states) ->
  (owner : Fiber Nat Bool (\_ => Unit) Unit String **
    (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 2 (registry (states 1)) = Just owner,
     ForeignBeginPlanView Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 2
       (worldState (states 1)) (registry (states 1)) owner LBeginTag (states 2)))
originalBeginPlan states packet = inspect (states 1) (checkedBeginOwner (fst fixtureDictionaries) (snd fixtureDictionaries)
  2 (states 1) (states 2) (beginEdge packet)) (beginEdge packet)
  where
    0 inspect : (source : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (owner : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries} 2 (registry source) = Just owner) ->
      (0 check : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) source = Just (LBeginTag, states 2)) ->
      (owner : Fiber Nat Bool (\_ => Unit) Unit String **
        (lookupFiber @{fst fixtureDictionaries} 2 (registry source) = Just owner,
         ForeignBeginPlanView Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 2
           (worldState source) (registry source) owner LBeginTag (states 2)))
    inspect (MkSystemState ambient cells) (owner ** found) check = (owner ** (found,
      foreignBeginPlanView (fst fixtureDictionaries) (snd fixtureDictionaries) 2 ambient cells owner found LBeginTag (states 2)
        (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2)
          (MkSystemState ambient cells) (states 2) LBeginTag check)))
