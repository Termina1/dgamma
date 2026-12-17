module DGamma.R228R182State

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Original R182 independent states, including the original right-first 7..9 intermediates.
public export
restoredIndependentState : Nat -> SystemState Nat R45Key R45Value Unit String
restoredIndependentState Z = MkSystemState () emptyContext
restoredIndependentState (S Z) = MkSystemState ()
  (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl)
restoredIndependentState (S (S Z)) = MkSystemState ()
  (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
    (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl)
restoredIndependentState (S (S (S Z))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (freshFiber r45Child Root), Bind 0 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S Z)))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (freshFiber r45Child Root), Bind 0 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S Z))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView)), Bind 0 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S (S Z)))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)), Bind 0 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S (S (S Z))))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView)), Bind 0 (freshFiber r45Child Root)]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S (S (S (S Z)))))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)), Bind 0 (freshFiber r45Child Root)]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S (S (S (S (S later))))))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)), Bind 0 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))

||| Both literal historical six-transition branches; False is the exact R189 source.
public export
0 restoredIndependentTrace : Bool -> Transitions (restoredIndependentState 0) (restoredIndependentState 6)
restoredIndependentTrace False =
  MoreTransitions
   (Fired {before = restoredIndependentState 0} {afterState = restoredIndependentState 1}
     r45NameEq r45KeyEq (OInsert 0 Root r45Child) OInsertTag Refl)
   (MoreTransitions
    (Fired {before = restoredIndependentState 1} {afterState = restoredIndependentState 2}
      r45NameEq r45KeyEq (OInsert 1 Root r45Child) OInsertTag Refl)
    (MoreTransitions
     (Fired {before = restoredIndependentState 2} {afterState = restoredIndependentState 3}
       r45NameEq r45KeyEq (LBegin 0) LBeginTag Refl)
     (MoreTransitions
      (Fired {before = restoredIndependentState 3} {afterState = restoredIndependentState 4}
        r45NameEq r45KeyEq (LAdvance 0) LFinishTag Refl)
      (MoreTransitions
       (Fired {before = restoredIndependentState 4} {afterState = restoredIndependentState 5}
         r45NameEq r45KeyEq (LBegin 1) LBeginTag Refl)
       (MoreTransitions
        (Fired {before = restoredIndependentState 5} {afterState = restoredIndependentState 6}
          r45NameEq r45KeyEq (LAdvance 1) LFinishTag Refl)
        NoTransitions)))))
restoredIndependentTrace True =
  MoreTransitions
   (Fired {before = restoredIndependentState 0} {afterState = restoredIndependentState 1}
     r45NameEq r45KeyEq (OInsert 0 Root r45Child) OInsertTag Refl)
   (MoreTransitions
    (Fired {before = restoredIndependentState 1} {afterState = restoredIndependentState 2}
      r45NameEq r45KeyEq (OInsert 1 Root r45Child) OInsertTag Refl)
    (MoreTransitions
     (Fired {before = restoredIndependentState 2} {afterState = restoredIndependentState 7}
       r45NameEq r45KeyEq (LBegin 1) LBeginTag Refl)
     (MoreTransitions
      (Fired {before = restoredIndependentState 7} {afterState = restoredIndependentState 8}
        r45NameEq r45KeyEq (LAdvance 1) LFinishTag Refl)
      (MoreTransitions
       (Fired {before = restoredIndependentState 8} {afterState = restoredIndependentState 9}
         r45NameEq r45KeyEq (LBegin 0) LBeginTag Refl)
       (MoreTransitions
        (Fired {before = restoredIndependentState 9} {afterState = restoredIndependentState 6}
          r45NameEq r45KeyEq (LAdvance 0) LFinishTag Refl)
        NoTransitions)))))

||| Original R182 adjacent swap witness, independent of the blocked negative fixture.
public export
restoredSwapZeroOne : AdjacentActorOrderSwap Nat [0, 1] [1, 0]
restoredSwapZeroOne = MkAdjacentActorOrderSwap [] 0 1 [] Refl Refl
  (\same => case same of Refl impossible)

||| Original six native alignment/discipline nodes; totality derives from the empty key type.
public export
0 restoredIndependentStructure :
  (ReachedFromEmpty Nat R45Key Unit String R45Value r45NameEq r45KeyEq (restoredIndependentState 6),
   RegistrationDiscipline r45Protocol r45NameEq (restoredIndependentTrace False),
   TraceComponentsTotal r45NameEq r45KeyEq (restoredIndependentTrace False))
restoredIndependentStructure =
  (MkReachedFromEmpty (restoredIndependentState 0) (restoredIndependentTrace False)
    (AlignedStep (OInsert 0 Root r45Child) OInsertTag Refl _ (AlignedStep (OInsert 1 Root r45Child) OInsertTag Refl _ (AlignedStep (LBegin 0) LBeginTag Refl _ (AlignedStep (LAdvance 0) LFinishTag Refl _ (AlignedStep (LBegin 1) LBeginTag Refl _ (AlignedStep (LAdvance 1) LFinishTag Refl _ AlignedEnd)))))) Refl Refl,
   (RegistrationDisciplineStep _ _ (1 ** Refl) (RegistrationDisciplineStep _ _ (1 ** Refl) (RegistrationDisciplineStep _ _ () (RegistrationDisciplineStep _ _ () (RegistrationDisciplineStep _ _ () (RegistrationDisciplineStep _ _ () RegistrationDisciplineEnd)))))),
   (TraceComponentsTotalStep _ _ (allStepsTotal (Fired {before = restoredIndependentState 0} {afterState = restoredIndependentState 1} r45NameEq r45KeyEq (OInsert 0 Root r45Child) OInsertTag Refl)) (TraceComponentsTotalStep _ _ (allStepsTotal (Fired {before = restoredIndependentState 1} {afterState = restoredIndependentState 2} r45NameEq r45KeyEq (OInsert 1 Root r45Child) OInsertTag Refl)) (TraceComponentsTotalStep _ _ (allStepsTotal (Fired {before = restoredIndependentState 2} {afterState = restoredIndependentState 3} r45NameEq r45KeyEq (LBegin 0) LBeginTag Refl)) (TraceComponentsTotalStep _ _ (allStepsTotal (Fired {before = restoredIndependentState 3} {afterState = restoredIndependentState 4} r45NameEq r45KeyEq (LAdvance 0) LFinishTag Refl)) (TraceComponentsTotalStep _ _ (allStepsTotal (Fired {before = restoredIndependentState 4} {afterState = restoredIndependentState 5} r45NameEq r45KeyEq (LBegin 1) LBeginTag Refl)) (TraceComponentsTotalStep _ _ (allStepsTotal (Fired {before = restoredIndependentState 5} {afterState = restoredIndependentState 6} r45NameEq r45KeyEq (LAdvance 1) LFinishTag Refl)) TraceComponentsTotalEnd)))))))
  where
    0 allStepsTotal :
      {before, afterState : SystemState Nat R45Key R45Value Unit String} ->
      (transition : Transition before afterState) ->
      TransitionComponentTotal r45NameEq r45KeyEq transition
    allStepsTotal transition fiber found active key occurrence = case key of _ impossible
