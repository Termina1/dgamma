module DGamma.L2R28ReleaseEpisode

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Root0 actually opens at 1. Its genuine child registrations and own
||| two advances are inside the installed core. The last A release is
||| selected from that actual core and owes its true source declaration.
public export
0 regroupedReleaseEpisode : ReleaseEpisode Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (anchorComponent True)
  (registeredState 0) (controlScheduleState True 3)
regroupedReleaseEpisode = MkReleaseEpisode (registeredState 1) (registeredState 2) (controlScheduleState True 2)
  (MoreTransitions (registeredEdge 0) NoTransitions) (MkBeginStep Refl) p2 1
  (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) True Refl
  (NoLifecycleByStep (registeredEdge 0) NoTransitions (\life => void (absurd life)) NoLifecycleByEnd)
  owned (EarlierLifeThere (registeredEdge 2) (EarlierLifeHere (registeredEdge 3) p4 Refl Refl))
  installed Refl Refl Here Here
  where
    0 p8 : Transitions (controlScheduleState True 1) (controlScheduleState True 2)
    p8 = MoreTransitions (controlScheduleEdge True 1) NoTransitions
    0 p7 : Transitions (registeredState 7) (controlScheduleState True 2)
    p7 = MoreTransitions (controlScheduleEdge True 0) p8
    0 p6 : Transitions (registeredState 6) (controlScheduleState True 2)
    p6 = MoreTransitions (registeredEdge 6) p7
    0 p5 : Transitions (registeredState 5) (controlScheduleState True 2)
    p5 = MoreTransitions (registeredEdge 5) p6
    0 p4 : Transitions (registeredState 4) (controlScheduleState True 2)
    p4 = MoreTransitions (registeredEdge 4) p5
    0 p3 : Transitions (registeredState 3) (controlScheduleState True 2)
    p3 = MoreTransitions (registeredEdge 3) p4
    0 p2 : Transitions (registeredState 2) (controlScheduleState True 2)
    p2 = MoreTransitions (registeredEdge 2) p3
    0 owned : ActorLifecycleOnlyExtended (fst fixtureDictionaries) 0 p2
    owned = ExtendedYieldedRegistrationStep (registeredEdge 2) p3 Refl
      (ExtendedLifecycleStep (registeredEdge 3) p4 Refl Refl
        (ExtendedYieldedRegistrationStep (registeredEdge 4) p5 Refl
          (ExtendedLifecycleStep (registeredEdge 5) p6 Refl Refl
            (ExtendedChildRetireStep (registeredEdge 6) p7 1 (freshFiber (anchorComponent True) (ChildOf 0)) Refl Refl Refl
              (ExtendedChildRetireStep (controlScheduleEdge True 0) p8 2 (freshFiber (anchorComponent False) (ChildOf 0)) Refl Refl Refl
                (ExtendedChildRemoveStep (controlScheduleEdge True 1) NoTransitions 2
                  (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) Refl Refl Refl ExtendedLifecycleEnd))))))
    0 installed : InstalledTrace Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 p2
    installed = InstalledStep (registeredAction 2) OInsertTag Refl p3 Refl
      (InstalledStep (registeredAction 3) LIterTag Refl p4 Refl
        (InstalledStep (registeredAction 4) OInsertTag Refl p5 Refl
          (InstalledStep (registeredAction 5) LFinishTag Refl p6 Refl
            (InstalledStep (registeredAction 6) ORetireTag Refl p7 Refl
              (InstalledStep (registeredAction 8) ORetireTag Refl p8 Refl
                (InstalledStep (registeredAction 9) ORemoveTag Refl NoTransitions Refl
                  (InstalledEnd Refl)))))))
