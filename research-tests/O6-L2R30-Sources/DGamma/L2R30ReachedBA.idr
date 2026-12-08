module DGamma.L2R30ReachedBA

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R28InternalLicense
import DGamma.L2R29LinkedSiblingRun
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the already-reached original cut is reused. Both alternate cuts
||| are defined by the exact delete operations of the producing square.
public export
baCut : Nat -> SystemState Nat Bool (\k => Unit) Unit String
baCut 0 = controlScheduleState False 1
baCut 1 = MkSystemState () (deleteBinding @{fst fixtureDictionaries} 2 (registry (controlScheduleState False 1)))
baCut _ = MkSystemState () (deleteBinding @{fst fixtureDictionaries} 1 (deleteBinding @{fst fixtureDictionaries} 2 (registry (controlScheduleState False 1))))

||| Native prefix through the last A release, parameterized by the actual
||| opposite checks. No alternative root checks or final trace are here.
public export
0 baStem :
  (0 beforeA : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 lastA : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  Transitions (registeredState 0) (baCut 2)
baStem early late = appendTransitions prefixThroughSiblingRetirements
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag early)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 1) ORemoveTag late) NoTransitions))

||| Keep the replayed root targets abstract. The exact four checked edges
||| are supplied by the finite producer, not selected by this consumer.
public export
0 baRun : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 beforeA : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 lastA : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  Transitions (registeredState 0) final
baRun early late birth4 birth5 = appendTransitions (baStem early late)
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag birth4)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag birth5) NoTransitions))
