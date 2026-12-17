module DGamma.L2R34License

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
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Three distinct native program counters. The third is after *two* real
||| L-Iters, and its own distinct tag 2 requests the neutral program leaf.
public export
0 siblingYields :
  (ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) 0 (anchorComponent True) (siblingState 2),
   ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) 0 (anchorComponent False) (siblingState 4),
   ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) 0 (siblingProgram []) (siblingState 6))
siblingYields =
  (MkParentRegistrationYield (siblingFrame 0) Refl (registeredStep 0) [registeredStep 1, registeredStep 2]
    _ EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl,
   MkParentRegistrationYield (siblingFrame 1) Refl (registeredStep 1) [registeredStep 2]
    _ EmptyView Refl (There Here) 0 1 Refl Refl 1 Refl Refl,
   MkParentRegistrationYield (siblingFrame 2) Refl (registeredStep 2) []
    _ EmptyView Refl (There (There Here)) 0 1 Refl Refl 2 Refl Refl)

||| Rebuild production discipline from the checked prefix itself. The
||| arbitrary later suffix must prove its own discipline and no recovery.
export
0 siblingPrefixLicense : {end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (suffix : Transitions (siblingState 10) end) ->
  (0 restLicense : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) suffix) ->
  (0 noLaterRecovery : NoParentRecovery 0 suffix) ->
  RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) (appendTransitions siblingPrefix suffix)
siblingPrefixLicense suffix restLicense noLaterRecovery = d0
  where
    0 tail10 : Transitions (siblingState 10) end
    tail10 = suffix
    0 tail9 : Transitions (siblingState 9) end
    tail9 = MoreTransitions (siblingEdge 9) tail10
    0 tail8 : Transitions (siblingState 8) end
    tail8 = MoreTransitions (siblingEdge 8) tail9
    0 tail7 : Transitions (siblingState 7) end
    tail7 = MoreTransitions (siblingEdge 7) tail8
    0 tail6 : Transitions (siblingState 6) end
    tail6 = MoreTransitions (siblingEdge 6) tail7
    0 tail5 : Transitions (siblingState 5) end
    tail5 = MoreTransitions (siblingEdge 5) tail6
    0 tail4 : Transitions (siblingState 4) end
    tail4 = MoreTransitions (siblingEdge 4) tail5
    0 tail3 : Transitions (siblingState 3) end
    tail3 = MoreTransitions (siblingEdge 3) tail4
    0 tail2 : Transitions (siblingState 2) end
    tail2 = MoreTransitions (siblingEdge 2) tail3
    0 tail1 : Transitions (siblingState 1) end
    tail1 = MoreTransitions (siblingEdge 1) tail2
    0 tail0 : Transitions (siblingState 0) end
    tail0 = MoreTransitions (siblingEdge 0) tail1
    0 impossible3 : ParentRecoveryStep 0 (siblingEdge 3) -> Void
    impossible3 (ParentLeaves Refl) impossible
    impossible3 (ParentDivertsBefore Refl) impossible
    impossible3 (ParentDivertsAfter same Refl) impossible
    impossible3 (ParentRaises same Refl) impossible
    0 impossible4 : ParentRecoveryStep 0 (siblingEdge 4) -> Void
    impossible4 (ParentLeaves Refl) impossible
    impossible4 (ParentDivertsBefore Refl) impossible
    impossible4 (ParentDivertsAfter Refl tag) impossible
    impossible4 (ParentRaises Refl tag) impossible
    0 impossible5 : ParentRecoveryStep 0 (siblingEdge 5) -> Void
    impossible5 (ParentLeaves Refl) impossible
    impossible5 (ParentDivertsBefore Refl) impossible
    impossible5 (ParentDivertsAfter same Refl) impossible
    impossible5 (ParentRaises same Refl) impossible
    0 impossible6 : ParentRecoveryStep 0 (siblingEdge 6) -> Void
    impossible6 (ParentLeaves Refl) impossible
    impossible6 (ParentDivertsBefore Refl) impossible
    impossible6 (ParentDivertsAfter Refl tag) impossible
    impossible6 (ParentRaises Refl tag) impossible
    0 impossible7 : ParentRecoveryStep 0 (siblingEdge 7) -> Void
    impossible7 (ParentLeaves Refl) impossible
    impossible7 (ParentDivertsBefore Refl) impossible
    impossible7 (ParentDivertsAfter same Refl) impossible
    impossible7 (ParentRaises same Refl) impossible
    0 impossible8 : ParentRecoveryStep 0 (siblingEdge 8) -> Void
    impossible8 (ParentLeaves Refl) impossible
    impossible8 (ParentDivertsBefore Refl) impossible
    impossible8 (ParentDivertsAfter Refl tag) impossible
    impossible8 (ParentRaises Refl tag) impossible
    0 impossible9 : ParentRecoveryStep 0 (siblingEdge 9) -> Void
    impossible9 (ParentLeaves Refl) impossible
    impossible9 (ParentDivertsBefore Refl) impossible
    impossible9 (ParentDivertsAfter Refl tag) impossible
    impossible9 (ParentRaises Refl tag) impossible
    0 noRecovery10 : NoParentRecovery 0 tail10
    noRecovery10 = noLaterRecovery
    0 noRecovery9 : NoParentRecovery 0 tail9
    noRecovery9 = NoParentRecoveryStep (siblingEdge 9) tail10 impossible9 noRecovery10
    0 noRecovery8 : NoParentRecovery 0 tail8
    noRecovery8 = NoParentRecoveryStep (siblingEdge 8) tail9 impossible8 noRecovery9
    0 noRecovery7 : NoParentRecovery 0 tail7
    noRecovery7 = NoParentRecoveryStep (siblingEdge 7) tail8 impossible7 noRecovery8
    0 noRecovery6 : NoParentRecovery 0 tail6
    noRecovery6 = NoParentRecoveryStep (siblingEdge 6) tail7 impossible6 noRecovery7
    0 noRecovery5 : NoParentRecovery 0 tail5
    noRecovery5 = NoParentRecoveryStep (siblingEdge 5) tail6 impossible5 noRecovery6
    0 noRecovery4 : NoParentRecovery 0 tail4
    noRecovery4 = NoParentRecoveryStep (siblingEdge 4) tail5 impossible4 noRecovery5
    0 noRecovery3 : NoParentRecovery 0 tail3
    noRecovery3 = NoParentRecoveryStep (siblingEdge 3) tail4 impossible3 noRecovery4
    0 firstYield : ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
      (fst fixtureDictionaries) 0 (anchorComponent True) (siblingState 2)
    firstYield = fst siblingYields
    0 secondYield : ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
      (fst fixtureDictionaries) 0 (anchorComponent False) (siblingState 4)
    secondYield = fst (snd siblingYields)
    0 thirdYield : ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
      (fst fixtureDictionaries) 0 (siblingProgram []) (siblingState 6)
    thirdYield = snd (snd siblingYields)
    0 d10 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail10
    d10 = restLicense
    0 d9 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail9
    d9 = RegistrationDisciplineStep (siblingEdge 9) tail10 () d10
    0 d8 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail8
    d8 = RegistrationDisciplineStep (siblingEdge 8) tail9 () d9
    0 d7 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail7
    d7 = RegistrationDisciplineStep (siblingEdge 7) tail8 () d8
    0 d6 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail6
    d6 = RegistrationDisciplineStep (siblingEdge 6) tail7 (thirdYield, ParentDoesNotRecover noRecovery7) d7
    0 d5 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail5
    d5 = RegistrationDisciplineStep (siblingEdge 5) tail6 () d6
    0 d4 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail4
    d4 = RegistrationDisciplineStep (siblingEdge 4) tail5 (secondYield, ParentDoesNotRecover noRecovery5) d5
    0 d3 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail3
    d3 = RegistrationDisciplineStep (siblingEdge 3) tail4 () d4
    0 d2 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail2
    d2 = RegistrationDisciplineStep (siblingEdge 2) tail3 (firstYield, ParentDoesNotRecover noRecovery3) d3
    0 d1 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail1
    d1 = RegistrationDisciplineStep (siblingEdge 1) tail2 () d2
    0 d0 : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) tail0
    d0 = RegistrationDisciplineStep (siblingEdge 0) tail1 (0 ** Refl) d1
