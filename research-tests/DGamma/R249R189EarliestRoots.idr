module DGamma.R249R189EarliestRoots

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249R189EmptyProvisionAvailable
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Availability at the two actual leading root slots. The only possible
||| earlier cut for the second root crosses an actual external root input.
||| The input's native prefix is used as the executable availability trail.
public export
0 r249R189EarliestRoots :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> (trace : Transitions initial final) ->
  rawClosingActionAt Nat R45Key Unit String R45Value 0 trace = Just (OInsert 0 Root r45Child) ->
  rawClosingActionAt Nat R45Key Unit String R45Value 1 trace = Just (OInsert 1 Root r45Child) ->
  ((offset, actor : Nat) -> (parent : Parent Nat) -> (component : Component R45Key R45Value Unit String) ->
    rawClosingActionAt Nat R45Key Unit String R45Value (S (S offset)) trace = Just (OInsert actor parent component) -> Void) ->
  {root : Nat} -> {component : Component R45Key R45Value Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
  EarliestAvailableRootBirth Nat R45Key Unit String R45Value r45NameEq r45KeyEq trace root component birth
r249R189EarliestRoots trace first second noLate {root} {component}
    (MkLocatedActionOccurrence before afterState NoTransitions step suffix exact split) =
  case justInjective (trans (sym first)
    (rawClosingActionAtLocated Nat R45Key Unit String R45Value trace (OInsert root Root component)
      (MkLocatedActionOccurrence before afterState NoTransitions step suffix exact split))) of
    Refl => MkEarliestAvailableRootBirth (AvailabilityEnd before) (r249R189EmptyProvisionAvailable before) earliestZero
  where
    0 earliestZero : (earlier : Nat) -> LT earlier 0 ->
      rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq r45Child earlier (AvailabilityEnd before) = False
    earliestZero earlier LTEZero impossible
r249R189EarliestRoots trace first second noLate {root} {component}
    (MkLocatedActionOccurrence before afterState (MoreTransitions {first = entry} earlier NoTransitions) step suffix exact split) =
  consume (headRequest earlier step suffix split)
    (justInjective (trans (sym second)
      (rawClosingActionAtLocated Nat R45Key Unit String R45Value trace (OInsert root Root component)
        (MkLocatedActionOccurrence before afterState (MoreTransitions earlier NoTransitions) step suffix exact split))))
  where
    0 headRequest : (early : Transition entry before) -> (chosen : Transition before afterState) ->
      (tail : Transitions afterState final) ->
      MoreTransitions early (MoreTransitions chosen tail) = trace -> transitionAction early = OInsert 0 Root r45Child
    headRequest (Fired ne ke request tag checked) chosen tail native = justInjective
      (trans (cong (rawClosingActionAt Nat R45Key Unit String R45Value 0) native) first)

    0 noEarlier : (early : Transition entry before) -> transitionAction early = OInsert 0 Root r45Child ->
      (position : Nat) -> LT position 1 ->
      rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq r45Child position
        (AvailabilityStep entry early NoTransitions (AvailabilityEnd before)) = False
    noEarlier (Fired ne ke request tag checked) firstRoot Z beforeOne =
      rewrite r249R189EmptyProvisionAvailable entry in rewrite firstRoot in Refl
    noEarlier early firstRoot (S farther) (LTESucc towardZero) = case towardZero of LTEZero impossible

    0 consume : transitionAction earlier = OInsert 0 Root r45Child ->
      OInsert 1 Root r45Child = OInsert root Root component ->
      EarliestAvailableRootBirth Nat R45Key Unit String R45Value r45NameEq r45KeyEq trace root component
        (MkLocatedActionOccurrence before afterState (MoreTransitions earlier NoTransitions) step suffix exact split)
    consume firstRoot sameRoot =
      MkEarliestAvailableRootBirth (AvailabilityStep entry earlier NoTransitions (AvailabilityEnd before))
        (replace {p = \candidate => rootDeclaredProvisionsFree Nat R45Key Unit String R45Value r45KeyEq candidate before = True}
          (justInjective (cong insertedComponent sameRoot)) (r249R189EmptyProvisionAvailable before))
        (\position, lower => replace {p = \candidate => rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq candidate position
            (AvailabilityStep entry earlier NoTransitions (AvailabilityEnd before)) = False}
          (justInjective (cong insertedComponent sameRoot)) (noEarlier earlier firstRoot position lower))
      where
        0 insertedComponent : Action Nat R45Key R45Value Unit String -> Maybe (Component R45Key R45Value Unit String)
        insertedComponent (OInsert _ _ payload) = Just payload
        insertedComponent _ = Nothing
r249R189EarliestRoots trace first second noLate {root} {component}
    (MkLocatedActionOccurrence before afterState (MoreTransitions firstEdge (MoreTransitions secondEdge prior)) step suffix exact split) =
  void (noLate (transitionCount prior) root Root component
    (rawClosingActionAtLocated Nat R45Key Unit String R45Value trace (OInsert root Root component)
      (MkLocatedActionOccurrence before afterState (MoreTransitions firstEdge (MoreTransitions secondEdge prior)) step suffix exact split)))
