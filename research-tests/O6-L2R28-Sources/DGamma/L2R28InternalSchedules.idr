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
