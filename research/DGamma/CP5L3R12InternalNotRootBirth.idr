module DGamma.CP5L3R12InternalNotRootBirth

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| A root Insert would itself certify a root input, so it cannot occur
||| at one of the checked internal positions of the external projection.
public export
0 l3r12InternalNotRootBirth : {nameEq : DecEq Nat} ->
  {before, afterState : SystemState Nat Void (const Unit) Unit Void} ->
  {step : Transition before afterState} -> (0 internal : RootOrchestrationStep nameEq step -> Void) ->
  isExternalRootBirthAction (transitionAction step) = False
l3r12InternalNotRootBirth {step} internal = observed (transitionAction step) Refl
  where
    0 observed : (action : Action Nat Void (const Unit) Unit Void) -> transitionAction step = action ->
      isExternalRootBirthAction action = False
    observed (OInsert actor Root component) exact = void (internal (RootInsertStep exact))
    observed (OInsert actor (ChildOf owner) component) _ = Refl
    observed (ORetire _) _ = Refl
    observed (ORemove _) _ = Refl
    observed (LBegin _) _ = Refl
    observed (LAdvance _) _ = Refl
    observed (LDivert _) _ = Refl
    observed (LLeave _) _ = Refl
    observed (LUnload _) _ = Refl
