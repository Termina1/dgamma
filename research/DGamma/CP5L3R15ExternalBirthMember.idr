module DGamma.CP5L3R15ExternalBirthMember

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12ExternalInputWord
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a located root birth into the structurally certified R12 external
||| roster. A skipped edge cannot be that birth; membership retains its
||| exact physical ordinal and entire action.
public export
0 l3r15ExternalBirthMember : {nameEq : DecEq Nat} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  {rows : List (Nat, Action Nat Void (const Unit) Unit Void)} ->
  {root : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  (start : Nat) -> L3R12ExternalInputWord nameEq start tape rows ->
  (birth : LocatedActionOccurrence (OInsert root Root component) tape) ->
  Elem (start + locatedActionOrdinal birth, OInsert root Root component) rows
l3r15ExternalBirthMember {nameEq} {root} {component} {rows} start external
  (MkLocatedActionOccurrence _ _ earlier edge suffix exact split) =
    inside start earlier edge suffix exact (replace {p = \trace => L3R12ExternalInputWord nameEq start trace rows} (sym split) external)
  where
    0 inside : {initial, before, afterState, finalState : SystemState Nat Void (const Unit) Unit Void} ->
      {entries : List (Nat, Action Nat Void (const Unit) Unit Void)} ->
      (offset : Nat) -> (earlier : Transitions initial before) -> (edge : Transition before afterState) ->
      (suffix : Transitions afterState finalState) -> transitionAction edge = OInsert root Root component ->
      L3R12ExternalInputWord nameEq offset (appendTransitions earlier (MoreTransitions edge suffix)) entries ->
      Elem (offset + transitionCount earlier, OInsert root Root component) entries
    inside offset NoTransitions _ _ exact (L3R12ExternalSkip _ _ internal _) = void (internal (RootInsertStep exact))
    inside offset NoTransitions _ _ exact (L3R12ExternalKeep {events} action _ _ _ observed _) =
      replace {p = \row => Elem row ((offset, action) :: events)}
        (cong2 (,) (sym (plusZeroRightNeutral offset)) (trans (sym observed) exact)) Here
    inside {entries} offset (MoreTransitions _ rest) edge suffix exact (L3R12ExternalSkip _ _ _ later) =
      replace {p = \ordinal => Elem (ordinal, OInsert root Root component) entries}
        (plusSuccRightSucc offset (transitionCount rest)) (inside (S offset) rest edge suffix exact later)
    inside offset (MoreTransitions _ rest) edge suffix exact (L3R12ExternalKeep {events} action _ _ _ _ later) =
      replace {p = \ordinal => Elem (ordinal, OInsert root Root component) ((offset, action) :: events)}
        (plusSuccRightSucc offset (transitionCount rest)) (There (inside (S offset) rest edge suffix exact later))
