module DGamma.CP5L3R12CoupleKeptExternal

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a kept root Insert consumes a root-generation equation. Matched
||| root controls are still skipped by the historical birth correspondence.
public export
0 l3r12CoupleKeptExternal : {nameEq : DecEq Nat} -> {mapping : RegistrationGenerationBijection Nat} ->
  {ordinal : Nat} -> {action : Action Nat Void (const Unit) Unit Void} ->
  {leftFirst, leftMiddle, leftEnd, rightFirst, rightMiddle, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  (leftEdge : Transition leftFirst leftMiddle) -> (leftTail : Transitions leftMiddle leftEnd) ->
  (rightEdge : Transition rightFirst rightMiddle) -> (rightTail : Transitions rightMiddle rightEnd) ->
  RootOrchestrationStep nameEq leftEdge ->
  (0 leftExact : transitionAction leftEdge = action) -> (0 rightExact : transitionAction rightEdge = action) ->
  (0 rootStamp : (root : Nat) -> (component : Component Void (const Unit) Unit Void) ->
    action = OInsert root Root component ->
    generationForward mapping (MkRegistrationGeneration root ordinal) = MkRegistrationGeneration root ordinal) ->
  ExternalRootBirthCorrespondence mapping (S ordinal) leftTail (S ordinal) rightTail ->
  ExternalRootBirthCorrespondence mapping ordinal (MoreTransitions leftEdge leftTail) ordinal (MoreTransitions rightEdge rightTail)
l3r12CoupleKeptExternal leftEdge leftTail rightEdge rightTail (RootInsertStep {n} {component} birth) leftExact rightExact rootStamp later =
  MatchExternalRootBirth leftEdge leftTail rightEdge rightTail birth (trans rightExact (trans (sym leftExact) birth))
    (rootStamp n component (trans (sym leftExact) birth)) later
l3r12CoupleKeptExternal leftEdge leftTail rightEdge rightTail (RootRetireStep {n} fiber found rooted retired) leftExact rightExact rootStamp later =
  SkipLeftNonExternalRootBirth (ORetire n) leftEdge leftTail retired Refl
    (SkipRightNonExternalRootBirth (ORetire n) rightEdge rightTail (trans rightExact (trans (sym leftExact) retired)) Refl later)
l3r12CoupleKeptExternal leftEdge leftTail rightEdge rightTail (RootRemoveStep {n} fiber found rooted removed) leftExact rightExact rootStamp later =
  SkipLeftNonExternalRootBirth (ORemove n) leftEdge leftTail removed Refl
    (SkipRightNonExternalRootBirth (ORemove n) rightEdge rightTail (trans rightExact (trans (sym leftExact) removed)) Refl later)
