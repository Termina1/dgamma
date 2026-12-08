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
