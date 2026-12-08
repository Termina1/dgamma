module DGamma.L2R27License

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R27Native
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual two program counters at the native child inserts. The second
||| is after the first callback's checked LIter, not a second catalog choice
||| at the first program counter.
export
0 registeredRequests :
  (ParentRegistrationYield registeredProtocol (fst fixtureDictionaries) 0 (anchorComponent True) (registeredState 2),
   ParentRegistrationYield registeredProtocol (fst fixtureDictionaries) 0 (anchorComponent False) (registeredState 4))
registeredRequests =
  (MkParentRegistrationYield first Refl (registeredStep 0) [registeredStep 1] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl,
   MkParentRegistrationYield second Refl (registeredStep 1) [] once EmptyView Refl (There Here) 0 1 Refl Refl 1 Refl Refl)
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber registeredParent Root
    first : Fiber Nat Bool (\key => Unit) Unit String
    first = setFiberLifecycle base (Reloading [registeredStep 0, registeredStep 1] id EmptyView)
    once : LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent) ->
      LocalState Bool (\key => Unit) Unit (componentProvisions registeredParent)
    once = pushLocalUndo @{snd fixtureDictionaries} (componentProvisions registeredParent) id id
    second : Fiber Nat Bool (\key => Unit) Unit String
    second = setFiberRuntime base (restrictOwnedPreservingOrder @{snd fixtureDictionaries}
      (componentProvisions registeredParent) (ownedValues (fiberTable base))) (Reloading [registeredStep 1] once EmptyView)

||| Both children actually retire in the very suffix of their respective
||| registrations, before any parent recovery. All root entries are ranked.
export
0 registeredDiscipline : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) registeredRun
registeredDiscipline = RegistrationDisciplineStep (registeredEdge 0) tail1 (0 ** Refl) d1
  where
    0 tail12 : Transitions (registeredState 12) (registeredState 12)
    tail12 = NoTransitions
    0 tail11 : Transitions (registeredState 11) (registeredState 12)
    tail11 = MoreTransitions (registeredEdge 11) tail12
    0 tail10 : Transitions (registeredState 10) (registeredState 12)
    tail10 = MoreTransitions (registeredEdge 10) tail11
    0 tail9 : Transitions (registeredState 9) (registeredState 12)
    tail9 = MoreTransitions (registeredEdge 9) tail10
    0 tail8 : Transitions (registeredState 8) (registeredState 12)
    tail8 = MoreTransitions (registeredEdge 8) tail9
    0 tail7 : Transitions (registeredState 7) (registeredState 12)
    tail7 = MoreTransitions (registeredEdge 7) tail8
    0 tail6 : Transitions (registeredState 6) (registeredState 12)
    tail6 = MoreTransitions (registeredEdge 6) tail7
    0 tail5 : Transitions (registeredState 5) (registeredState 12)
    tail5 = MoreTransitions (registeredEdge 5) tail6
    0 tail4 : Transitions (registeredState 4) (registeredState 12)
    tail4 = MoreTransitions (registeredEdge 4) tail5
    0 tail3 : Transitions (registeredState 3) (registeredState 12)
    tail3 = MoreTransitions (registeredEdge 3) tail4
    0 tail2 : Transitions (registeredState 2) (registeredState 12)
    tail2 = MoreTransitions (registeredEdge 2) tail3
    0 tail1 : Transitions (registeredState 1) (registeredState 12)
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
    0 noRecovery7 : ParentRecoveryStep 0 (registeredEdge 7) -> Void
    noRecovery7 (ParentLeaves Refl) impossible
    noRecovery7 (ParentDivertsBefore Refl) impossible
    noRecovery7 (ParentDivertsAfter Refl exact) impossible
    noRecovery7 (ParentRaises Refl exact) impossible
    0 childBRetirement : ChildRetirementProvenance 0 2 tail5
    childBRetirement = ChildRetiredBeforeParent (ChildRetiresLater (registeredEdge 5) tail6 noRecovery5
      (ChildRetiresLater (registeredEdge 6) tail7 noRecovery6
        (ChildRetiresLater (registeredEdge 7) tail8 noRecovery7 (ChildRetiresNow (registeredEdge 8) tail9 Refl))))
    0 childARetirement : ChildRetirementProvenance 0 1 tail3
    childARetirement = ChildRetiredBeforeParent (ChildRetiresLater (registeredEdge 3) tail4 noRecovery3
      (ChildRetiresLater (registeredEdge 4) tail5 noRecovery4
        (ChildRetiresLater (registeredEdge 5) tail6 noRecovery5 (ChildRetiresNow (registeredEdge 6) tail7 Refl))))
    0 d12 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail12
    d12 = RegistrationDisciplineEnd
    0 d11 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail11
    d11 = RegistrationDisciplineStep (registeredEdge 11) tail12 (1 ** Refl) d12
    0 d10 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail10
    d10 = RegistrationDisciplineStep (registeredEdge 10) tail11 (1 ** Refl) d11
    0 d9 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail9
    d9 = RegistrationDisciplineStep (registeredEdge 9) tail10 () d10
    0 d8 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail8
    d8 = RegistrationDisciplineStep (registeredEdge 8) tail9 () d9
    0 d7 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail7
    d7 = RegistrationDisciplineStep (registeredEdge 7) tail8 () d8
    0 d6 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail6
    d6 = RegistrationDisciplineStep (registeredEdge 6) tail7 () d7
    0 d5 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail5
    d5 = RegistrationDisciplineStep (registeredEdge 5) tail6 () d6
    0 d4 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail4
    d4 = RegistrationDisciplineStep (registeredEdge 4) tail5 (snd registeredRequests, childBRetirement) d5
    0 d3 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail3
    d3 = RegistrationDisciplineStep (registeredEdge 3) tail4 () d4
    0 d2 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail2
    d2 = RegistrationDisciplineStep (registeredEdge 2) tail3 (fst registeredRequests, childARetirement) d3
    0 d1 : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) tail1
    d1 = RegistrationDisciplineStep (registeredEdge 1) tail2 () d2
