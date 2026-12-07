module DGamma.L2R20Frontier

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19Root5Passage
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The predecessor and replacement observations refer to the SAME physical
||| cut. Neither observation substitutes a word for an indexed split.
export
0 nativePassageCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (nativeActionAt (transitionCount (passagePrefix passage)) old = Just (passageCrossed passage),
   nativeActionAt (transitionCount (passagePrefix passage)) new = Just (OInsert (passageRoot passage) Root (passageComponent passage)))
nativePassageCut passage =
  (atHead (passagePrefix passage) (passageOldCross passage)
    (MoreTransitions (passageOldRoot passage) (passageOldTail passage)) (passageOldSplit passage)
    (passageCrossed passage) (passageOldCrossAction passage),
   atHead (passagePrefix passage) (passageNewRoot passage)
    (MoreTransitions (passageNewCross passage) (passageNewTail passage)) (passageNewSplit passage)
    (OInsert (passageRoot passage) Root (passageComponent passage)) (passageNewRootAction passage))
  where
    0 atHead : {before, afterState, end : SystemState name key value world error} ->
      {global : Transitions initial end} ->
      (pre : Transitions initial before) -> (step : Transition before afterState) -> (rest : Transitions afterState end) ->
      (0 split : appendTransitions pre (MoreTransitions step rest) = global) ->
      (action : Action name key value world error) -> (0 label : transitionAction step = action) ->
      nativeActionAt (transitionCount pre) global = Just action
    atHead pre (Fired ne ke actual tag ok) rest split action label =
      trans (cong (nativeActionAt (transitionCount pre)) (sym split))
        (trans (cong (\slot => nativeActionAt slot (appendTransitions pre (MoreTransitions (Fired ne ke actual tag ok) rest)))
          (sym (plusZeroRightNeutral (transitionCount pre))))
          (trans (nativeActionAtAfterPrefix pre (MoreTransitions (Fired ne ke actual tag ok) rest) 0) (cong Just label)))
