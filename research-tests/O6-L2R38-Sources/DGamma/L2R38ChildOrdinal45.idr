module DGamma.L2R38ChildOrdinal45

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33ReachedRegistration
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35NeutralLocation
import DGamma.L2R35NeutralOrdinals
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38ActualRoot45
import DGamma.L2R38SharedHistory
import DGamma.L2R38IntegrateRoot45
import DGamma.L2R38ActualCapital45
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Child3 at actual ordinal 6, still fresh at its original cut. This
||| strict comparison is against every physical own-life occurrence,
||| including the two checked Child3 lifecycle edges in the extended run.
export
0 childTimingThroughSharedFrame : {0 end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 full : Transitions (siblingState 0) end} -> (frame : SharedNoChildFrame siblingPrefix full) ->
  (birth : LocatedGeneratedRegistration 3 0 (siblingProgram []) full **
    (registrationOrdinal birth = 6,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
       @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing,
     (action : Action Nat Bool (\key => Unit) Unit String) ->
     (life : LocatedActionOccurrence action full) ->
     isLifecycleAction action = True -> actionOwner action = 3 ->
     LT (registrationOrdinal birth) (locatedActionOrdinal life)))
childTimingThroughSharedFrame {end} frame = replace {p = payload} (sharedSplit frame) carry
  where
    0 payload : Transitions (siblingState 0) end -> Type
    payload trace = (birth : LocatedGeneratedRegistration 3 0 (siblingProgram []) trace **
      (registrationOrdinal birth = 6,
       lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
         @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing,
       (action : Action Nat Bool (\key => Unit) Unit String) ->
       (life : LocatedActionOccurrence action trace) ->
       isLifecycleAction action = True -> actionOwner action = 3 ->
       LT (registrationOrdinal birth) (locatedActionOrdinal life)))
    0 carry : payload (appendTransitions siblingPrefix (changedTail frame))
    carry = case sharedNeutralBirth (changedTail frame) of
      (birth ** (slot, fresh)) => (birth ** (slot, fresh, \_, life, isLife, owned =>
        replace {p = \earlier => LT earlier (locatedActionOrdinal life)} (sym slot)
          (neutralLifeAfterBirthOrdinal (changedTail frame) life isLife owned)))
