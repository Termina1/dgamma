module DGamma.R249R189RelatedRows

import DGamma.Calculus
import DGamma.CP3
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R249R189OriginalRows

%default total
%unbound_implicits off

||| Read the right row's component and parent from its actual control
||| relation, not from equality with a guessed literal endpoint state.
public export
0 r249R189RelatedRows :
  (state : SystemState Nat R45Key R45Value Unit String) ->
  ControlEquivalent Nat R45Key Unit String R45Value r45NameEq (restoredIndependentState 6) state ->
  (actor : Nat) -> (row : Fiber Nat R45Key R45Value Unit String) ->
  lookupFiber @{r45NameEq} actor (registry state) = Just row ->
  (fiberComponent row = r45Child, fiberParent row = Root)
r249R189RelatedRows state control actor row found =
  inspect (lookupFiber @{r45NameEq} actor (registry (restoredIndependentState 6))) row Refl
    (replace {p = FiberControlMaybeRelated (lookupFiber @{r45NameEq} actor (registry (restoredIndependentState 6)))}
      found (controlPointwise control actor))
  where
    0 inspect : (seen : Maybe (Fiber Nat R45Key R45Value Unit String)) ->
      (rightRow : Fiber Nat R45Key R45Value Unit String) ->
      lookupFiber @{r45NameEq} actor (registry (restoredIndependentState 6)) = seen ->
      FiberControlMaybeRelated seen (Just rightRow) -> (fiberComponent rightRow = r45Child, fiberParent rightRow = Root)
    inspect (Just _) _ from (SomeControlFibers (FibersControlRelated {component} leftParent rightParent leftRetired rightRetired
      leftTable rightTable leftLifecycle rightLifecycle sameParent sameRetired sameLifecycle)) =
      case fst r249R189OriginalRows actor (MkFiber component leftParent leftRetired leftTable leftLifecycle) from of
        (sameComponent, root) => (sameComponent, trans (sym sameParent) root)
