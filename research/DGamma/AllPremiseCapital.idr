module DGamma.AllPremiseCapital

import DGamma.AllPremiseEffects
import DGamma.AllPremiseProtocol
import DGamma.AllPremiseTape
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R213LocalRowMaps
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
record Capital {first, last : W} (tape : Transitions first last) where
  constructor MkCapital
  0 aligned : AlignedTransitions Nat () () Void (const ()) names keys tape
  0 disciplined : RegistrationDiscipline protocol names tape
  0 provisionTotal : TraceComponentsTotal names keys tape
  0 reads : EdgeReads tape

0 capitalEnd : {state : W} -> Capital (the (Transitions state state) NoTransitions)
capitalEnd = MkCapital AlignedEnd RegistrationDisciplineEnd TraceComponentsTotalEnd ReadsEnd

0 capitalStep : {first, middle, last : W} ->
  (action : Cmd) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{names} @{keys} action first = Just (tag, middle)) ->
  (tail : Transitions middle last) ->
  (0 discipline : RegistrationStepDiscipline protocol names action first tail) ->
  (0 hasTotality : TransitionComponentTotal names keys (Fired {before = first} {afterState = middle} names keys action tag checked)) ->
  (0 semantics : EdgeRead (Fired {before = first} {afterState = middle} names keys action tag checked)) ->
  Capital tail -> Capital (MoreTransitions (Fired {before = first} {afterState = middle} names keys action tag checked) tail)
capitalStep {first} {middle} action tag checked tail discipline hasTotality semantics capital =
  MkCapital (AlignedStep action tag checked tail (aligned capital))
    (RegistrationDisciplineStep (Fired {before = first} {afterState = middle} names keys action tag checked) tail discipline (disciplined capital))
    (TraceComponentsTotalStep (Fired {before = first} {afterState = middle} names keys action tag checked) tail hasTotality (provisionTotal capital))
    (ReadsStep (Fired {before = first} {afterState = middle} names keys action tag checked) tail semantics (reads capital))

0 observedTotal : {before, after : W} -> (edge : Transition before after) -> (observed : Actor) ->
  lookupFiber @{names} (actionOwner (transitionAction edge)) (registry after) = Just observed ->
  (isActive (fiberLifecycle observed) = True -> ActiveFiberProvidesAll keys observed) ->
  TransitionComponentTotal names keys edge
observedTotal edge observed found activeTotal actual actualFound active =
  case justInjective (trans (sym found) actualFound) of
    Refl => activeTotal active

0 inactiveTotal : {fiber : Actor} -> isActive (fiberLifecycle fiber) = False ->
  isActive (fiberLifecycle fiber) = True -> ActiveFiberProvidesAll keys fiber
inactiveTotal no yes = absurd (trans (sym no) yes)

0 emptyTotal : {fiber : Actor} -> dependencies (componentProvisions (fiberComponent fiber)) = [] ->
  isActive (fiberLifecycle fiber) = True -> ActiveFiberProvidesAll keys fiber
emptyTotal empty _ k declared = absurd (replace {p = Elem k} empty declared)

0 providerTotal : isActive (fiberLifecycle pActive) = True -> ActiveFiberProvidesAll keys pActive
providerTotal _ () _ = Refl

0 retiredProviderTotal : isActive (fiberLifecycle pRet) = True -> ActiveFiberProvidesAll keys pRet
retiredProviderTotal _ () _ = Refl

0 childYield : ParentRegistrationYield protocol names 2 child cut8
childYield = MkParentRegistrationYield rRun Refl (installStep (Just 0) emptyOwned) [] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl

0 neverFinishRecovers : ParentRecoveryStep 2 edge9 -> Void
neverFinishRecovers evidence = case evidence of
  ParentLeaves Refl impossible
  ParentDivertsBefore Refl impossible
  ParentDivertsAfter Refl Refl impossible
  ParentRaises Refl Refl impossible

0 unloadR : EdgeRead edge16
unloadR = totalRowCongruence (\(MkEffectState () _) => Refl)
  (totalRowWrite names 2 (const (ownedValues (fiberTable rEnd))))

0 unloadC : EdgeRead edge17
unloadC = totalRowCongruence (\(MkEffectState () ts) => Refl)
  (totalRowWrite names 1 (\row => ownedValues (restrictOwnedPreservingOrder @{keys} emptySpec row)))

0 unloadP : EdgeRead edge18
unloadP = totalRowCongruence (\(MkEffectState () _) => Refl)
  (totalRowWrite names 0 (const (ownedValues (fiberTable pEnd))))

0 tailShared19 : Transitions cut19 cut19
tailShared19 = NoTransitions

0 capitalShared19 : Capital tailShared19
capitalShared19 = capitalEnd

0 tailShared18 : Transitions cut18 cut19
tailShared18 = MoreTransitions edge18 tailShared19

0 capitalShared18 : Capital tailShared18
capitalShared18 = capitalStep {first = cut18} {middle = cut19} (LUnload 0) LUnloadTag edge18Checked tailShared19
  () (observedTotal edge18 pEnd Refl (inactiveTotal {fiber = pEnd} Refl)) unloadP capitalShared19

0 tailShared17 : Transitions cut17 cut19
tailShared17 = MoreTransitions edge17 tailShared18

0 capitalShared17 : Capital tailShared17
capitalShared17 = capitalStep {first = cut17} {middle = cut18} (LUnload 1) LUnloadTag edge17Checked tailShared18
  () (observedTotal edge17 cEnd Refl (inactiveTotal {fiber = cEnd} Refl)) unloadC capitalShared18

0 tailShared16 : Transitions cut16 cut19
tailShared16 = MoreTransitions edge16 tailShared17

0 capitalShared16 : Capital tailShared16
capitalShared16 = capitalStep {first = cut16} {middle = cut17} (LUnload 2) LUnloadTag edge16Checked tailShared17
  () (observedTotal edge16 rEnd Refl (inactiveTotal {fiber = rEnd} Refl)) unloadR capitalShared17

0 tailL15 : Transitions cut15 cut19
tailL15 = MoreTransitions edge15 tailShared16

0 capitalL15 : Capital tailL15
capitalL15 = capitalStep {first = cut15} {middle = cut16} (LLeave 2) LLeaveTag edge15Checked tailShared16
  () (observedTotal edge15 rLeave Refl (inactiveTotal {fiber = rLeave} Refl)) () capitalShared16

0 tailR15 : Transitions otherCut15 cut19
tailR15 = MoreTransitions otherEdge15 tailShared16

0 capitalR15 : Capital tailR15
capitalR15 = capitalStep {first = otherCut15} {middle = cut16} (LLeave 1) LLeaveTag otherEdge15Checked tailShared16
  () (observedTotal otherEdge15 cLeave Refl (inactiveTotal {fiber = cLeave} Refl)) () capitalShared16

0 tailL14 : Transitions cut14 cut19
tailL14 = MoreTransitions edge14 tailL15

0 capitalL14 : Capital tailL14
capitalL14 = capitalStep {first = cut14} {middle = cut15} (LLeave 1) LLeaveTag edge14Checked tailL15
  () (observedTotal edge14 cLeave Refl (inactiveTotal {fiber = cLeave} Refl)) () capitalL15

0 tailR14 : Transitions cut14 cut19
tailR14 = MoreTransitions otherEdge14 tailR15

0 capitalR14 : Capital tailR14
capitalR14 = capitalStep {first = cut14} {middle = otherCut15} (LLeave 2) LLeaveTag otherEdge14Checked tailR15
  () (observedTotal otherEdge14 rLeave Refl (inactiveTotal {fiber = rLeave} Refl)) () capitalR15

0 tailL13 : Transitions cut13 cut19
tailL13 = MoreTransitions edge13 tailL14

0 capitalL13 : Capital tailL13
capitalL13 = capitalStep {first = cut13} {middle = cut14} (LLeave 0) LLeaveTag edge13Checked tailL14
  () (observedTotal edge13 pLeave Refl (inactiveTotal {fiber = pLeave} Refl)) () capitalL14

0 tailR13 : Transitions cut13 cut19
tailR13 = MoreTransitions edge13 tailR14

0 capitalR13 : Capital tailR13
capitalR13 = capitalStep {first = cut13} {middle = cut14} (LLeave 0) LLeaveTag edge13Checked tailR14
  () (observedTotal edge13 pLeave Refl (inactiveTotal {fiber = pLeave} Refl)) () capitalR14

0 tailL12 : Transitions cut12 cut19
tailL12 = MoreTransitions edge12 tailL13

0 capitalL12 : Capital tailL12
capitalL12 = capitalStep {first = cut12} {middle = cut13} (ORetire 2) ORetireTag edge12Checked tailL13
  () (observedTotal edge12 rRet Refl (emptyTotal {fiber = rRet} Refl)) () capitalL13

0 tailR12 : Transitions cut12 cut19
tailR12 = MoreTransitions edge12 tailR13

0 capitalR12 : Capital tailR12
capitalR12 = capitalStep {first = cut12} {middle = cut13} (ORetire 2) ORetireTag edge12Checked tailR13
  () (observedTotal edge12 rRet Refl (emptyTotal {fiber = rRet} Refl)) () capitalR13

0 tailL11 : Transitions cut11 cut19
tailL11 = MoreTransitions edge11 tailL12

0 capitalL11 : Capital tailL11
capitalL11 = capitalStep {first = cut11} {middle = cut12} (ORetire 0) ORetireTag edge11Checked tailL12
  () (observedTotal edge11 pRet Refl (retiredProviderTotal)) () capitalL12

0 tailR11 : Transitions cut11 cut19
tailR11 = MoreTransitions edge11 tailR12

0 capitalR11 : Capital tailR11
capitalR11 = capitalStep {first = cut11} {middle = cut12} (ORetire 0) ORetireTag edge11Checked tailR12
  () (observedTotal edge11 pRet Refl (retiredProviderTotal)) () capitalR12

0 tailL10 : Transitions cut10 cut19
tailL10 = MoreTransitions edge10 tailL11

0 capitalL10 : Capital tailL10
capitalL10 = capitalStep {first = cut10} {middle = cut11} (ORetire 3) ORetireTag edge10Checked tailL11
  () (observedTotal edge10 jRet Refl (inactiveTotal {fiber = jRet} Refl)) () capitalL11

0 tailR10 : Transitions cut10 cut19
tailR10 = MoreTransitions edge10 tailR11

0 capitalR10 : Capital tailR10
capitalR10 = capitalStep {first = cut10} {middle = cut11} (ORetire 3) ORetireTag edge10Checked tailR11
  () (observedTotal edge10 jRet Refl (inactiveTotal {fiber = jRet} Refl)) () capitalR11

0 tailL9 : Transitions cut9 cut19
tailL9 = MoreTransitions edge9 tailL10

0 capitalL9 : Capital tailL9
capitalL9 = capitalStep {first = cut9} {middle = cut10} (LAdvance 2) LFinishTag edge9Checked tailL10
  () (observedTotal edge9 rActive Refl (emptyTotal {fiber = rActive} Refl)) (Refl, InstallRead emptySpec (Just 0) emptyOwned Refl) capitalL10

0 tailR9 : Transitions cut9 cut19
tailR9 = MoreTransitions edge9 tailR10

0 capitalR9 : Capital tailR9
capitalR9 = capitalStep {first = cut9} {middle = cut10} (LAdvance 2) LFinishTag edge9Checked tailR10
  () (observedTotal edge9 rActive Refl (emptyTotal {fiber = rActive} Refl)) (Refl, InstallRead emptySpec (Just 0) emptyOwned Refl) capitalR10

0 tailL8 : Transitions cut8 cut19
tailL8 = MoreTransitions edge8 tailL9

0 capitalL8 : Capital tailL8
capitalL8 = capitalStep {first = cut8} {middle = cut9} (OInsert 3 (ChildOf 2) child) OInsertTag edge8Checked tailL9
  (childYield, ChildRetiredBeforeParent (ChildRetiresLater edge9 tailL10 neverFinishRecovers (ChildRetiresNow edge10 tailL11 Refl))) (observedTotal edge8 j0 Refl (inactiveTotal {fiber = j0} Refl)) () capitalL9

0 tailR8 : Transitions cut8 cut19
tailR8 = MoreTransitions edge8 tailR9

0 capitalR8 : Capital tailR8
capitalR8 = capitalStep {first = cut8} {middle = cut9} (OInsert 3 (ChildOf 2) child) OInsertTag edge8Checked tailR9
  (childYield, ChildRetiredBeforeParent (ChildRetiresLater edge9 tailR10 neverFinishRecovers (ChildRetiresNow edge10 tailR11 Refl))) (observedTotal edge8 j0 Refl (inactiveTotal {fiber = j0} Refl)) () capitalR9

0 tailL7 : Transitions cut7 cut19
tailL7 = MoreTransitions edge7 tailL8

0 capitalL7 : Capital tailL7
capitalL7 = capitalStep {first = cut7} {middle = cut8} (LBegin 2) LBeginTag edge7Checked tailL8
  () (observedTotal edge7 rRun Refl (inactiveTotal {fiber = rRun} Refl)) () capitalL8

0 tailR7 : Transitions cut7 cut19
tailR7 = MoreTransitions edge7 tailR8

0 capitalR7 : Capital tailR7
capitalR7 = capitalStep {first = cut7} {middle = cut8} (LBegin 2) LBeginTag edge7Checked tailR8
  () (observedTotal edge7 rRun Refl (inactiveTotal {fiber = rRun} Refl)) () capitalR8

0 tailL6 : Transitions cut6 cut19
tailL6 = MoreTransitions edge6 tailL7

0 capitalL6 : Capital tailL6
capitalL6 = capitalStep {first = cut6} {middle = cut7} (LAdvance 1) LFinishTag edge6Checked tailL7
  () (observedTotal edge6 cActive Refl (emptyTotal {fiber = cActive} Refl)) (Refl, EmptyRead cRun Refl (ProviderView 0 EmptyView) Refl) capitalL7

0 tailR6 : Transitions cut6 cut19
tailR6 = MoreTransitions edge6 tailR7

0 capitalR6 : Capital tailR6
capitalR6 = capitalStep {first = cut6} {middle = cut7} (LAdvance 1) LFinishTag edge6Checked tailR7
  () (observedTotal edge6 cActive Refl (emptyTotal {fiber = cActive} Refl)) (Refl, EmptyRead cRun Refl (ProviderView 0 EmptyView) Refl) capitalR7

0 tailL5 : Transitions cut5 cut19
tailL5 = MoreTransitions edge5 tailL6

0 capitalL5 : Capital tailL5
capitalL5 = capitalStep {first = cut5} {middle = cut6} (LBegin 1) LBeginTag edge5Checked tailL6
  () (observedTotal edge5 cRun Refl (inactiveTotal {fiber = cRun} Refl)) () capitalL6

0 tailR5 : Transitions cut5 cut19
tailR5 = MoreTransitions edge5 tailR6

0 capitalR5 : Capital tailR5
capitalR5 = capitalStep {first = cut5} {middle = cut6} (LBegin 1) LBeginTag edge5Checked tailR6
  () (observedTotal edge5 cRun Refl (inactiveTotal {fiber = cRun} Refl)) () capitalR6

0 tailL4 : Transitions cut4 cut19
tailL4 = MoreTransitions edge4 tailL5

0 capitalL4 : Capital tailL4
capitalL4 = capitalStep {first = cut4} {middle = cut5} (LAdvance 0) LFinishTag edge4Checked tailL5
  () (observedTotal edge4 pActive Refl (providerTotal)) (Refl, InstallRead keySpec Nothing keyRow Refl) capitalL5

0 tailR4 : Transitions cut4 cut19
tailR4 = MoreTransitions edge4 tailR5

0 capitalR4 : Capital tailR4
capitalR4 = capitalStep {first = cut4} {middle = cut5} (LAdvance 0) LFinishTag edge4Checked tailR5
  () (observedTotal edge4 pActive Refl (providerTotal)) (Refl, InstallRead keySpec Nothing keyRow Refl) capitalR5

0 tailL3 : Transitions cut3 cut19
tailL3 = MoreTransitions edge3 tailL4

0 capitalL3 : Capital tailL3
capitalL3 = capitalStep {first = cut3} {middle = cut4} (LBegin 0) LBeginTag edge3Checked tailL4
  () (observedTotal edge3 pRun Refl (inactiveTotal {fiber = pRun} Refl)) () capitalL4

0 tailR3 : Transitions cut3 cut19
tailR3 = MoreTransitions edge3 tailR4

0 capitalR3 : Capital tailR3
capitalR3 = capitalStep {first = cut3} {middle = cut4} (LBegin 0) LBeginTag edge3Checked tailR4
  () (observedTotal edge3 pRun Refl (inactiveTotal {fiber = pRun} Refl)) () capitalR4

0 tailL2 : Transitions cut2 cut19
tailL2 = MoreTransitions edge2 tailL3

0 capitalL2 : Capital tailL2
capitalL2 = capitalStep {first = cut2} {middle = cut3} (OInsert 2 Root registrar) OInsertTag edge2Checked tailL3
  (0 ** Refl) (observedTotal edge2 r0 Refl (inactiveTotal {fiber = r0} Refl)) () capitalL3

0 tailR2 : Transitions cut2 cut19
tailR2 = MoreTransitions edge2 tailR3

0 capitalR2 : Capital tailR2
capitalR2 = capitalStep {first = cut2} {middle = cut3} (OInsert 2 Root registrar) OInsertTag edge2Checked tailR3
  (0 ** Refl) (observedTotal edge2 r0 Refl (inactiveTotal {fiber = r0} Refl)) () capitalR3

0 tailL1 : Transitions cut1 cut19
tailL1 = MoreTransitions edge1 tailL2

0 capitalL1 : Capital tailL1
capitalL1 = capitalStep {first = cut1} {middle = cut2} (OInsert 1 Root consumer) OInsertTag edge1Checked tailL2
  (1 ** Refl) (observedTotal edge1 c0 Refl (inactiveTotal {fiber = c0} Refl)) () capitalL2

0 tailR1 : Transitions cut1 cut19
tailR1 = MoreTransitions edge1 tailR2

0 capitalR1 : Capital tailR1
capitalR1 = capitalStep {first = cut1} {middle = cut2} (OInsert 1 Root consumer) OInsertTag edge1Checked tailR2
  (1 ** Refl) (observedTotal edge1 c0 Refl (inactiveTotal {fiber = c0} Refl)) () capitalR2

0 tailL0 : Transitions cut0 cut19
tailL0 = MoreTransitions edge0 tailL1

0 capitalL0 : Capital tailL0
capitalL0 = capitalStep {first = cut0} {middle = cut1} (OInsert 0 Root provider) OInsertTag edge0Checked tailL1
  (0 ** Refl) (observedTotal edge0 p0 Refl (inactiveTotal {fiber = p0} Refl)) () capitalL1

0 tailR0 : Transitions cut0 cut19
tailR0 = MoreTransitions edge0 tailR1

0 capitalR0 : Capital tailR0
capitalR0 = capitalStep {first = cut0} {middle = cut1} (OInsert 0 Root provider) OInsertTag edge0Checked tailR1
  (0 ** Refl) (observedTotal edge0 p0 Refl (inactiveTotal {fiber = p0} Refl)) () capitalR1

export
0 leftCapital : Capital leftTape
leftCapital = capitalL0

export
0 rightCapital : Capital rightTape
rightCapital = capitalR0

export
0 leftIndependent : TraceIndependent Nat () () Void (const ()) keys leftTape
leftIndependent = independentFromReads (reads leftCapital)

export
0 rightIndependent : TraceIndependent Nat () () Void (const ()) keys rightTape
rightIndependent = independentFromReads (reads rightCapital)
