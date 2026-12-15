module DGamma.CP5L3R14DisciplineFromStep

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R14CertifyRetirePlan
import DGamma.CP5L3R14StepEvidence
import DGamma.CP5L3R14YieldFromObserved
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r14DisciplineFromStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {afterState, finalState : SystemState name key value world error} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (action : Action name key value world error) -> (before : SystemState name key value world error) ->
  (suffix : Transitions afterState finalState) -> L3R14StepEvidence protocol nameEq action before suffix ->
  RegistrationStepDiscipline protocol nameEq action before suffix
l3r14DisciplineFromStep protocol nameEq (OInsert child Root component) before suffix ranked = ranked
l3r14DisciplineFromStep protocol nameEq (OInsert child (ChildOf parent) component) before suffix (cell, (site ** success)) =
  ( l3r14YieldFromObserved protocol nameEq parent component before
      (lookupFiber @{nameEq} parent (registry before)) Refl cell,
    ChildRetiredBeforeParent (l3r14CertifyRetirePlan nameEq parent child suffix site success))
l3r14DisciplineFromStep _ _ (ORetire _) _ _ _ = ()
l3r14DisciplineFromStep _ _ (ORemove _) _ _ _ = ()
l3r14DisciplineFromStep _ _ (LBegin _) _ _ _ = ()
l3r14DisciplineFromStep _ _ (LAdvance _) _ _ _ = ()
l3r14DisciplineFromStep _ _ (LDivert _) _ _ _ = ()
l3r14DisciplineFromStep _ _ (LLeave _) _ _ _ = ()
l3r14DisciplineFromStep _ _ (LUnload _) _ _ _ = ()
