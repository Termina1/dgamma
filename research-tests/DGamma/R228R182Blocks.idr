module DGamma.R228R182Blocks

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Select the exact two native installed source windows.
public export
0 restoredIndependentBlocks : (actor : Nat) -> Elem actor [0, 1] ->
  LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    actor (restoredIndependentTrace False)
restoredIndependentBlocks Z member = MkLocatedOpenEpisodeBlock
  (restoredIndependentState 2) (restoredIndependentState 3) (restoredIndependentState 4)
  (MoreTransitions (Fired {before = restoredIndependentState 0} {afterState = restoredIndependentState 1} r45NameEq r45KeyEq (OInsert 0 Root r45Child) OInsertTag Refl) (MoreTransitions (Fired {before = restoredIndependentState 1} {afterState = restoredIndependentState 2} r45NameEq r45KeyEq (OInsert 1 Root r45Child) OInsertTag Refl) NoTransitions))
  (MkBeginStep Refl) (MoreTransitions (Fired {before = restoredIndependentState 3} {afterState = restoredIndependentState 4} r45NameEq r45KeyEq (LAdvance 0) LFinishTag Refl) NoTransitions)
  (InstalledStep (LAdvance 0) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
  (MoreTransitions (Fired {before = restoredIndependentState 4} {afterState = restoredIndependentState 5} r45NameEq r45KeyEq (LBegin 1) LBeginTag Refl) (MoreTransitions (Fired {before = restoredIndependentState 5} {afterState = restoredIndependentState 6} r45NameEq r45KeyEq (LAdvance 1) LFinishTag Refl) NoTransitions))
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible) (NoLifecycleByStep _ _ (\life => case life of Refl impossible) NoLifecycleByEnd))
  (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible) NoLifecycleByEnd)) Refl Refl
restoredIndependentBlocks (S Z) member = MkLocatedOpenEpisodeBlock
  (restoredIndependentState 4) (restoredIndependentState 5) (restoredIndependentState 6)
  (MoreTransitions (Fired {before = restoredIndependentState 0} {afterState = restoredIndependentState 1} r45NameEq r45KeyEq (OInsert 0 Root r45Child) OInsertTag Refl) (MoreTransitions (Fired {before = restoredIndependentState 1} {afterState = restoredIndependentState 2} r45NameEq r45KeyEq (OInsert 1 Root r45Child) OInsertTag Refl) (MoreTransitions (Fired {before = restoredIndependentState 2} {afterState = restoredIndependentState 3} r45NameEq r45KeyEq (LBegin 0) LBeginTag Refl) (MoreTransitions (Fired {before = restoredIndependentState 3} {afterState = restoredIndependentState 4} r45NameEq r45KeyEq (LAdvance 0) LFinishTag Refl) NoTransitions))))
  (MkBeginStep Refl) (MoreTransitions (Fired {before = restoredIndependentState 5} {afterState = restoredIndependentState 6} r45NameEq r45KeyEq (LAdvance 1) LFinishTag Refl) NoTransitions)
  (InstalledStep (LAdvance 1) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
  NoTransitions
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible) (NoLifecycleByStep _ _ (\life => case life of Refl impossible) (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible) NoLifecycleByEnd))))
  NoLifecycleByEnd Refl Refl
restoredIndependentBlocks (S (S later)) member = case member of
  Here impossible
  There Here impossible
  There (There absent) => case absent of Here impossible; There rest impossible

||| Exact old order and empty physical gap on the selected source windows.
public export
0 restoredIndependentBlockOrder : (earlier, later : Nat) ->
  (earlierMember : Elem earlier [0, 1]) -> (laterMember : Elem later [0, 1]) ->
  BeforeIn earlier later [0, 1] ->
  BlockBefore Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    (restoredIndependentTrace False) earlier later
    (restoredIndependentBlocks earlier earlierMember) (restoredIndependentBlocks later laterMember)
restoredIndependentBlockOrder _ _ earlierMember laterMember (BeforeHere following) =
  case following of
    Here => MkBlockBefore NoTransitions Refl
    There absent => case absent of Here impossible; There rest impossible
restoredIndependentBlockOrder _ _ earlierMember laterMember (BeforeThere following) =
  case following of
    BeforeHere absent => case absent of Here impossible; There rest impossible
    BeforeThere absent => case absent of BeforeHere member impossible; BeforeThere rest impossible

||| Original decomposition: actual coverage and range disjointness.
public export
0 restoredIndependentDecomposition : ActorBlockDecomposition Nat R45Key Unit String
  R45Value r45NameEq r45KeyEq [0, 1] (restoredIndependentTrace False)
restoredIndependentDecomposition = MkActorBlockDecomposition restoredIndependentBlocks
  restoredIndependentBlockOrder
  (\earlier, later, earlierMember, laterMember, ordered, earlierPosition, laterPosition,
    earlierBound, laterBound, same => case ordered of
      BeforeHere following => case following of
        Here => LTEImpliesNotGT (LTESucc earlierBound)
          (replace {p = \endpoint => LTE 4 endpoint} (sym same)
            (lteAddRight {m = laterPosition} 4))
        There absent => case absent of Here impossible; There rest impossible
      BeforeThere following => case following of
        BeforeHere absent => case absent of Here impossible; There rest impossible
        BeforeThere absent =>
          case absent of BeforeHere member impossible; BeforeThere rest impossible)
  (CoveredOrchestrationStep _ _ Refl
    (CoveredOrchestrationStep _ _ Refl
      (CoveredLifecycleStep _ _ Refl Here
        (CoveredLifecycleStep _ _ Refl Here
          (CoveredLifecycleStep _ _ Refl (There Here)
            (CoveredLifecycleStep _ _ Refl (There Here) LifecycleActorsCoveredEnd))))))

||| Exact old safety package, including its genuine accepted right-first begin.
public export
0 restoredIndependentSafety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value
  r45Protocol r45NameEq r45KeyEq restoredSwapZeroOne (restoredIndependentTrace False)
  restoredIndependentDecomposition restoredIndependentBundle
restoredIndependentSafety = MkAdjacentActorSwapSafety Here (There Here) (BeforeHere Here)
  (restoredIndependentBlockOrder 0 1 Here (There Here) (BeforeHere Here))
  (NoGeneratedChildStep _ _ (\parent, component, same => case same of Refl impossible)
    NoGeneratedChildEnd)
  (NoGeneratedChildStep _ _ (\parent, component, same => case same of Refl impossible)
    NoGeneratedChildEnd)
  (MkCheckedEarlyApplication (restoredIndependentState 7) Refl) Refl
