module DGamma.L2R28InternalLicense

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
import DGamma.L2R28InternalSchedules
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Reuse the genuine two yields and authenticate both children's retirement
||| in the new native suffixes. The remainder is not presumed disciplined.
export
0 licenseThroughRetireA : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  (tail : Transitions (registeredState 7) last) ->
  (0 restLicensed : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail) ->
  (0 childBRetires : ChildRetiresBeforeRecovery 0 2 tail) ->
  RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) (appendTransitions commonControlPrefix tail)
licenseThroughRetireA {last} tail restLicensed childBRetires =
  RegistrationDisciplineStep (registeredEdge 0) tail1 (0 ** Refl) d1
  where
    0 tail6 : Transitions (registeredState 6) last
    tail6 = MoreTransitions (registeredEdge 6) tail
    0 tail5 : Transitions (registeredState 5) last
    tail5 = MoreTransitions (registeredEdge 5) tail6
    0 tail4 : Transitions (registeredState 4) last
    tail4 = MoreTransitions (registeredEdge 4) tail5
    0 tail3 : Transitions (registeredState 3) last
    tail3 = MoreTransitions (registeredEdge 3) tail4
    0 tail2 : Transitions (registeredState 2) last
    tail2 = MoreTransitions (registeredEdge 2) tail3
    0 tail1 : Transitions (registeredState 1) last
    tail1 = MoreTransitions (registeredEdge 1) tail2
    0 noRecovery3 : ParentRecoveryStep 0 (registeredEdge 3) -> Void
    noRecovery3 (ParentLeaves Refl) impossible
    noRecovery3 (ParentDivertsBefore Refl) impossible
    noRecovery3 (ParentDivertsAfter exact Refl) impossible
    noRecovery3 (ParentRaises exact Refl) impossible
    0 noRecovery4 : ParentRecoveryStep 0 (registeredEdge 4) -> Void
    noRecovery4 (ParentLeaves Refl) impossible
    noRecovery4 (ParentDivertsBefore Refl) impossible
    noRecovery4 (ParentDivertsAfter Refl exact) impossible
    noRecovery4 (ParentRaises Refl exact) impossible
    0 noRecovery5 : ParentRecoveryStep 0 (registeredEdge 5) -> Void
    noRecovery5 (ParentLeaves Refl) impossible
    noRecovery5 (ParentDivertsBefore Refl) impossible
    noRecovery5 (ParentDivertsAfter exact Refl) impossible
    noRecovery5 (ParentRaises exact Refl) impossible
    0 noRecovery6 : ParentRecoveryStep 0 (registeredEdge 6) -> Void
    noRecovery6 (ParentLeaves Refl) impossible
    noRecovery6 (ParentDivertsBefore Refl) impossible
    noRecovery6 (ParentDivertsAfter Refl exact) impossible
    noRecovery6 (ParentRaises Refl exact) impossible
    0 childA : ChildRetirementProvenance 0 1 tail3
    childA = ChildRetiredBeforeParent (ChildRetiresLater (registeredEdge 3) tail4 noRecovery3
      (ChildRetiresLater (registeredEdge 4) tail5 noRecovery4
        (ChildRetiresLater (registeredEdge 5) tail6 noRecovery5 (ChildRetiresNow (registeredEdge 6) tail Refl))))
    0 childB : ChildRetirementProvenance 0 2 tail5
    childB = ChildRetiredBeforeParent (ChildRetiresLater (registeredEdge 5) tail6 noRecovery5
      (ChildRetiresLater (registeredEdge 6) tail noRecovery6 childBRetires))
    0 d6 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail6
    d6 = RegistrationDisciplineStep (registeredEdge 6) tail () restLicensed
    0 d5 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail5
    d5 = RegistrationDisciplineStep (registeredEdge 5) tail6 () d6
    0 d4 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail4
    d4 = RegistrationDisciplineStep (registeredEdge 4) tail5 (snd registeredRequests, childB) d5
    0 d3 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail3
    d3 = RegistrationDisciplineStep (registeredEdge 3) tail4 () d4
    0 d2 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail2
    d2 = RegistrationDisciplineStep (registeredEdge 2) tail3 (fst registeredRequests, childA) d3
    0 d1 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail1
    d1 = RegistrationDisciplineStep (registeredEdge 1) tail2 () d2

||| Full registration discipline on each reordered, checked whole run. The
||| child suffix proofs are not transported from a different event order.
export
0 reorderedRegistration : (order : Bool) -> RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) (controlScheduleRun order)
reorderedRegistration False = licenseThroughRetireA (controlScheduleSuffix False)
  (RegistrationDisciplineStep (controlScheduleEdge False 0) t1 ()
    (RegistrationDisciplineStep (controlScheduleEdge False 1) t2 ()
      (RegistrationDisciplineStep (controlScheduleEdge False 2) t3 ()
        (RegistrationDisciplineStep (controlScheduleEdge False 3) t4 (1 ** Refl)
          (RegistrationDisciplineStep (controlScheduleEdge False 4) NoTransitions (1 ** Refl) RegistrationDisciplineEnd)))))
  (ChildRetiresNow (controlScheduleEdge False 0) t1 Refl)
  where
    0 t4 : Transitions (controlScheduleState False 4) (controlScheduleState False 5)
    t4 = MoreTransitions (controlScheduleEdge False 4) NoTransitions
    0 t3 : Transitions (controlScheduleState False 3) (controlScheduleState False 5)
    t3 = MoreTransitions (controlScheduleEdge False 3) t4
    0 t2 : Transitions (controlScheduleState False 2) (controlScheduleState False 5)
    t2 = MoreTransitions (controlScheduleEdge False 2) t3
    0 t1 : Transitions (controlScheduleState False 1) (controlScheduleState False 5)
    t1 = MoreTransitions (controlScheduleEdge False 1) t2
reorderedRegistration True = licenseThroughRetireA (controlScheduleSuffix True)
  (RegistrationDisciplineStep (controlScheduleEdge True 0) t1 ()
    (RegistrationDisciplineStep (controlScheduleEdge True 1) t2 ()
      (RegistrationDisciplineStep (controlScheduleEdge True 2) t3 ()
        (RegistrationDisciplineStep (controlScheduleEdge True 3) t4 (1 ** Refl)
          (RegistrationDisciplineStep (controlScheduleEdge True 4) NoTransitions (1 ** Refl) RegistrationDisciplineEnd)))))
  (ChildRetiresNow (controlScheduleEdge True 0) t1 Refl)
  where
    0 t4 : Transitions (controlScheduleState True 4) (controlScheduleState True 5)
    t4 = MoreTransitions (controlScheduleEdge True 4) NoTransitions
    0 t3 : Transitions (controlScheduleState True 3) (controlScheduleState True 5)
    t3 = MoreTransitions (controlScheduleEdge True 3) t4
    0 t2 : Transitions (controlScheduleState True 2) (controlScheduleState True 5)
    t2 = MoreTransitions (controlScheduleEdge True 2) t3
    0 t1 : Transitions (controlScheduleState True 1) (controlScheduleState True 5)
    t1 = MoreTransitions (controlScheduleEdge True 1) t2
