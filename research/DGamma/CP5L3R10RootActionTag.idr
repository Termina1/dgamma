module DGamma.CP5L3R10RootActionTag

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4RecoverySelectedStep
import DGamma.CP5L3R7FixtureComponents
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Derive rule tags of the two relevant checked root actions from their
||| actual successful rules, whether the location is original or replayed.
public export
0 l3r10RootActionTag :
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  (retirement : Bool) ->
  (occurrence : LocatedActionOccurrence
    (if retirement then ORetire 0 else OInsert 0 Root (l3r7FixtureComponent 0)) tape) ->
  transitionTag (locatedTransition occurrence) = if retirement then ORetireTag else OInsertTag
l3r10RootActionTag False occurrence = insertion (locatedTransition occurrence) (locatedAction occurrence)
  where
    0 observed :
      (nameEq : DecEq Nat) -> (keyEq : DecEq Void) -> (actor : Nat) -> (parent : Parent Nat) ->
      (component : Component Void (const Unit) Unit Void) -> (ambient : Unit) ->
      (registry : Registry Nat Void (const Unit) Unit Void) -> (tag : RuleTag) ->
      (afterState : SystemState Nat Void (const Unit) Unit Void) ->
      ForeignInsertPlanView Nat Void Unit Void (const Unit) nameEq keyEq actor parent component ambient registry tag afterState ->
      tag = OInsertTag
    observed nameEq keyEq actor parent component ambient registry _ _ (MkForeignInsertPlanView absent guards) = Refl

    0 insertion : {before, afterState : SystemState Nat Void (const Unit) Unit Void} ->
      (step : Transition before afterState) ->
      transitionAction step = OInsert 0 Root (l3r7FixtureComponent 0) -> transitionTag step = OInsertTag
    insertion {before = MkSystemState ambient source} {afterState}
      (Fired nameEq keyEq actual tag checked) exact = case exact of
        Refl => observed nameEq keyEq 0 Root (l3r7FixtureComponent 0) ambient source tag afterState
          (foreignInsertPlanView nameEq keyEq 0 Root (l3r7FixtureComponent 0) ambient source tag afterState
            (checkedActionProjects nameEq keyEq (OInsert 0 Root (l3r7FixtureComponent 0))
              (MkSystemState ambient source) afterState tag checked))
l3r10RootActionTag True occurrence = retirementTag (locatedTransition occurrence) (locatedAction occurrence)
  where
    0 retirementTag : {before, afterState : SystemState Nat Void (const Unit) Unit Void} ->
      (step : Transition before afterState) -> transitionAction step = ORetire 0 -> transitionTag step = ORetireTag
    retirementTag {before} {afterState} (Fired nameEq keyEq actual tag checked) exact = case exact of
      Refl => successfulRetireTag nameEq keyEq 0 before afterState tag
        (checkedActionProjects nameEq keyEq (ORetire 0) before afterState tag checked)
