module DGamma.L2R28InternalSchedules

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27License
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Both schedules retain the exact prefix up through Retire1@6. They
||| take Retire2@7; the release order is A then B (False) or B then A (True).
||| Each cut is built from its own actual preceding registry operations.
public export
controlScheduleState : Bool -> Nat -> SystemState Nat Bool (\key => Unit) Unit String
controlScheduleState False = states
  where
    source : Registry Nat Bool (\key => Unit) Unit String
    source = registry (registeredState 7)
    retiredBoth : Registry Nat Bool (\key => Unit) Unit String
    retiredBoth = replaceBinding @{fst fixtureDictionaries} 2
      (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) source
    releasedFirst : Registry Nat Bool (\key => Unit) Unit String
    releasedFirst = deleteBinding @{fst fixtureDictionaries} 1 retiredBoth
    releasedBoth : Registry Nat Bool (\key => Unit) Unit String
    releasedBoth = deleteBinding @{fst fixtureDictionaries} 2 releasedFirst
    rootA : Registry Nat Bool (\key => Unit) Unit String
    rootA = insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root) releasedBoth Refl
    rootB : Registry Nat Bool (\key => Unit) Unit String
    rootB = insertBinding @{fst fixtureDictionaries} 5 (freshFiber (anchorComponent False) Root) rootA Refl
    states : Nat -> SystemState Nat Bool (\key => Unit) Unit String
    states 0 = registeredState 7
    states 1 = MkSystemState () retiredBoth
    states 2 = MkSystemState () releasedFirst
    states 3 = MkSystemState () releasedBoth
    states 4 = MkSystemState () rootA
    states _ = MkSystemState () rootB
controlScheduleState True = states
  where
    source : Registry Nat Bool (\key => Unit) Unit String
    source = registry (registeredState 7)
    retiredBoth : Registry Nat Bool (\key => Unit) Unit String
    retiredBoth = replaceBinding @{fst fixtureDictionaries} 2
      (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) source
    releasedFirst : Registry Nat Bool (\key => Unit) Unit String
    releasedFirst = deleteBinding @{fst fixtureDictionaries} 2 retiredBoth
    releasedBoth : Registry Nat Bool (\key => Unit) Unit String
    releasedBoth = deleteBinding @{fst fixtureDictionaries} 1 releasedFirst
    rootA : Registry Nat Bool (\key => Unit) Unit String
    rootA = insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root) releasedBoth Refl
    rootB : Registry Nat Bool (\key => Unit) Unit String
    rootB = insertBinding @{fst fixtureDictionaries} 5 (freshFiber (anchorComponent False) Root) rootA Refl
    states : Nat -> SystemState Nat Bool (\key => Unit) Unit String
    states 0 = registeredState 7
    states 1 = MkSystemState () retiredBoth
    states 2 = MkSystemState () releasedFirst
    states 3 = MkSystemState () releasedBoth
    states 4 = MkSystemState () rootA
    states _ = MkSystemState () rootB

||| Native guards at every new cut, including both actual child-control
||| checks and both roots, for each independently operated release order.
public export
0 controlScheduleEdge : (releaseBA : Bool) -> (slot : Fin 5) ->
  Transition (controlScheduleState releaseBA (finToNat slot)) (controlScheduleState releaseBA (S (finToNat slot)))
controlScheduleEdge False 0 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 2) ORetireTag Refl
controlScheduleEdge False 1 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 1) ORemoveTag Refl
controlScheduleEdge False 2 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag Refl
controlScheduleEdge False 3 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 10) OInsertTag Refl
controlScheduleEdge False 4 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 11) OInsertTag Refl
controlScheduleEdge True 0 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 2) ORetireTag Refl
controlScheduleEdge True 1 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag Refl
controlScheduleEdge True 2 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 1) ORemoveTag Refl
controlScheduleEdge True 3 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 10) OInsertTag Refl
controlScheduleEdge True 4 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 11) OInsertTag Refl

||| The licensed registered prefix, unmodified through both yields,
||| actual LFinish and Retire1. Nothing past this prefix is reused.
public export
0 commonControlPrefix : Transitions (registeredState 0) (registeredState 7)
commonControlPrefix = MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1)
  (MoreTransitions (registeredEdge 2) (MoreTransitions (registeredEdge 3) (MoreTransitions (registeredEdge 4)
    (MoreTransitions (registeredEdge 5) (MoreTransitions (registeredEdge 6) NoTransitions))))))

public export
0 controlScheduleSuffix : (order : Bool) -> Transitions (controlScheduleState order 0) (controlScheduleState order 5)
controlScheduleSuffix order = MoreTransitions (controlScheduleEdge order 0) (MoreTransitions (controlScheduleEdge order 1)
  (MoreTransitions (controlScheduleEdge order 2) (MoreTransitions (controlScheduleEdge order 3)
    (MoreTransitions (controlScheduleEdge order 4) NoTransitions))))

public export
0 controlScheduleRun : (order : Bool) -> Transitions (registeredState 0) (controlScheduleState order 5)
controlScheduleRun False = appendTransitions commonControlPrefix (controlScheduleSuffix False)
controlScheduleRun True = appendTransitions commonControlPrefix (controlScheduleSuffix True)
