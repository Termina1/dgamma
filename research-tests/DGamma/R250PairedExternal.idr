module DGamma.R250PairedExternal

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import DGamma.R250BirthTails
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Match the three actual external inputs; skip the shared parent Begin
||| and child birth as internal, then consume the two genuine tails.
public export
0 r250PairedExternal : SameExternalOrchestration r45NameEq (r250PairedTape False) (r250PairedTape True)
r250PairedExternal =
  MatchExternalInput (OInsert 0 Root r45Parent) _ _ (RootInsertStep Refl) _ _ (RootInsertStep Refl) Refl Refl
    (MatchExternalInput (OInsert 1 Root r45Child) _ _ (RootInsertStep Refl) _ _ (RootInsertStep Refl) Refl Refl
      (MatchExternalInput (OInsert 2 Root r45Child) _ _ (RootInsertStep Refl) _ _ (RootInsertStep Refl) Refl Refl
        (SkipLeftInternal _ _ (notRootLife Refl)
          (SkipRightInternal _ _ (notRootLife Refl)
            (SkipLeftInternal _ _ notRootBirth
              (SkipRightInternal _ _ notRootBirth
                (stripLeft (fst (r250BirthTails False)) (fst (r250BirthTails True)))))))))
  where
    0 notRootLife : {first, next : SystemState Nat R45Key R45Value Unit String} ->
      {edge : Transition first next} ->
      isLifecycleAction (transitionAction edge) = True -> RootOrchestrationStep r45NameEq edge -> Void
    notRootLife life (RootInsertStep label) =
      case trans (sym (cong isLifecycleAction label)) life of Refl impossible
    notRootLife life (RootRetireStep row found parent label) =
      case trans (sym (cong isLifecycleAction label)) life of Refl impossible
    notRootLife life (RootRemoveStep row found parent label) =
      case trans (sym (cong isLifecycleAction label)) life of Refl impossible

    0 notRootBirth : RootOrchestrationStep r45NameEq (r250NativeEdge 4) -> Void
    notRootBirth (RootInsertStep label) = case label of Refl impossible
    notRootBirth (RootRetireStep row found parent label) = case label of Refl impossible
    notRootBirth (RootRemoveStep row found parent label) = case label of Refl impossible

    0 stripRight : {stop, first, final : SystemState Nat R45Key R45Value Unit String} ->
      {tape : Transitions first final} -> LifecycleOnly tape ->
      SameExternalOrchestration r45NameEq (NoTransitions {state = stop}) tape
    stripRight LifecycleOnlyEnd = SameExternalOrchestrationEnd
    stripRight (LifecycleOnlyStep edge rest life tail) =
      SkipRightInternal edge rest (notRootLife life) (stripRight tail)

    0 stripLeft : {leftFirst, leftEnd, rightFirst, rightEnd : SystemState Nat R45Key R45Value Unit String} ->
      {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
      LifecycleOnly left -> LifecycleOnly right -> SameExternalOrchestration r45NameEq left right
    stripLeft LifecycleOnlyEnd right = stripRight right
    stripLeft (LifecycleOnlyStep edge rest life tail) right =
      SkipLeftInternal edge rest (notRootLife life) (stripLeft tail right)
