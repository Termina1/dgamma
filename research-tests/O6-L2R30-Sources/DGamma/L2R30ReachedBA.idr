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

||| Assemble a physically contiguous same-owner episode on the produced
||| pair. The release lookup is after *that* B check and immediately before
||| *that* A check. All earlier evidence comes from the registered prefix.
public export
0 baEpisode :
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  ReleaseEpisode Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (anchorComponent True)
    (registeredState 0) (baCut 2)
baEpisode early late = MkReleaseEpisode (registeredState 1) (registeredState 2) (baCut 1)
  (MoreTransitions (registeredEdge 0) NoTransitions) (MkBeginStep Refl) p2 1
  (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) True late
  (NoLifecycleByStep (registeredEdge 0) NoTransitions (\life => void (absurd life)) NoLifecycleByEnd)
  owned (EarlierLifeThere (registeredEdge 2) (EarlierLifeHere (registeredEdge 3) p4 Refl Refl))
  installed Refl Refl Here Here
  where
    0 removeB : Transition (baCut 0) (baCut 1)
    removeB = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag early
    0 p8 : Transitions (baCut 0) (baCut 1)
    p8 = MoreTransitions removeB NoTransitions
    0 p7 : Transitions (registeredState 7) (baCut 1)
    p7 = MoreTransitions (controlScheduleEdge False 0) p8
    0 p6 : Transitions (registeredState 6) (baCut 1)
    p6 = MoreTransitions (registeredEdge 6) p7
    0 p5 : Transitions (registeredState 5) (baCut 1)
    p5 = MoreTransitions (registeredEdge 5) p6
    0 p4 : Transitions (registeredState 4) (baCut 1)
    p4 = MoreTransitions (registeredEdge 4) p5
    0 p3 : Transitions (registeredState 3) (baCut 1)
    p3 = MoreTransitions (registeredEdge 3) p4
    0 p2 : Transitions (registeredState 2) (baCut 1)
    p2 = MoreTransitions (registeredEdge 2) p3
    0 owned : ActorLifecycleOnlyExtended (fst fixtureDictionaries) 0 p2
    owned = ExtendedYieldedRegistrationStep (registeredEdge 2) p3 Refl
      (ExtendedLifecycleStep (registeredEdge 3) p4 Refl Refl
        (ExtendedYieldedRegistrationStep (registeredEdge 4) p5 Refl
          (ExtendedLifecycleStep (registeredEdge 5) p6 Refl Refl
            (ExtendedChildRetireStep (registeredEdge 6) p7 1 (freshFiber (anchorComponent True) (ChildOf 0)) Refl Refl Refl
              (ExtendedChildRetireStep (controlScheduleEdge False 0) p8 2 (freshFiber (anchorComponent False) (ChildOf 0)) Refl Refl Refl
                (ExtendedChildRemoveStep removeB NoTransitions 2
                  (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) Refl Refl Refl ExtendedLifecycleEnd))))))
    0 installed : InstalledTrace Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 p2
    installed = InstalledStep (registeredAction 2) OInsertTag Refl p3 Refl
      (InstalledStep (registeredAction 3) LIterTag Refl p4 Refl
        (InstalledStep (registeredAction 4) OInsertTag Refl p5 Refl
          (InstalledStep (registeredAction 5) LFinishTag Refl p6 Refl
            (InstalledStep (registeredAction 6) ORetireTag Refl p7 Refl
              (InstalledStep (ORetire 2) ORetireTag Refl p8 Refl
                (InstalledStep (ORemove 2) ORemoveTag early NoTransitions Refl
                  (InstalledEnd Refl)))))))

||| Rebuild production registration discipline on this very output. The
||| Retire2 at the end of the literal shared prefix licenses the prior
||| yield; root ranks come from the original protocol, not the external word.
export
0 baDiscipline : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) (baRun early late birth4 birth5)
baDiscipline {middle} {final} early late birth4 birth5 =
  licenseThroughRetireA (MoreTransitions (controlScheduleEdge False 0) fromCut)
    (RegistrationDisciplineStep (controlScheduleEdge False 0) fromCut ()
      (RegistrationDisciplineStep rb afterB () (RegistrationDisciplineStep ra afterA ()
        (RegistrationDisciplineStep f4 after4 (1 ** Refl) (RegistrationDisciplineStep f5 NoTransitions (1 ** Refl) RegistrationDisciplineEnd)))))
    (ChildRetiresNow (controlScheduleEdge False 0) fromCut Refl)
  where
    0 rb : Transition (baCut 0) (baCut 1)
    rb = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag early
    0 ra : Transition (baCut 1) (baCut 2)
    ra = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 1) ORemoveTag late
    0 f4 : Transition (baCut 2) middle
    f4 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag birth4
    0 f5 : Transition middle final
    f5 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag birth5
    0 after4 : Transitions middle final
    after4 = MoreTransitions f5 NoTransitions
    0 afterA : Transitions (baCut 2) final
    afterA = MoreTransitions f4 after4
    0 afterB : Transitions (baCut 1) final
    afterB = MoreTransitions ra afterA
    0 fromCut : Transitions (baCut 0) final
    fromCut = MoreTransitions rb afterB
