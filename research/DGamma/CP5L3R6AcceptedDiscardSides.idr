module DGamma.CP5L3R6AcceptedDiscardSides

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6DiscardSideScan
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Project the exact accepted asynchronous scanner, preserving each actual
||| discard decision and index. No new classifier or chosen scan is supplied.
export
0 l3r6AcceptedDiscardSides :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {renaming : RegistrationGenerationBijection name} ->
  {leftOrdinal, rightOrdinal : Nat} -> {leftIndex, rightIndex, leftResult, rightResult : RegistrationIndexState name} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {pendingLeft, pendingRight : List (RegistrationEvent name key world error value)} ->
  RegistrationTraceCorrespondence nameEq renaming leftOrdinal leftIndex left leftResult
    rightOrdinal rightIndex right rightResult pendingLeft pendingRight ->
  (L3R6DiscardSideScan nameEq leftOrdinal leftIndex left leftResult,
   L3R6DiscardSideScan nameEq rightOrdinal rightIndex right rightResult)
l3r6AcceptedDiscardSides RegistrationCorrespondenceEnd = (L3R6DiscardSideEnd, L3R6DiscardSideEnd)
l3r6AcceptedDiscardSides (SkipLeftNonRegistration action step rest exact _ later) =
  case l3r6AcceptedDiscardSides later of
    (lhs, rhs) => (L3R6DiscardSideSkip action step rest exact lhs, rhs)
l3r6AcceptedDiscardSides (SkipRightNonRegistration action step rest exact _ later) =
  case l3r6AcceptedDiscardSides later of
    (lhs, rhs) => (lhs, L3R6DiscardSideSkip action step rest exact rhs)
l3r6AcceptedDiscardSides (DiscardLeftDeletedRegistration step rest exact discarded later) =
  case l3r6AcceptedDiscardSides later of
    (lhs, rhs) => (L3R6DiscardSideClosed step rest exact discarded lhs, rhs)
l3r6AcceptedDiscardSides (DiscardRightDeletedRegistration step rest exact discarded later) =
  case l3r6AcceptedDiscardSides later of
    (lhs, rhs) => (lhs, L3R6DiscardSideClosed step rest exact discarded rhs)
l3r6AcceptedDiscardSides (QueueLeftGeneratedRegistration step rest exact retained later) =
  case l3r6AcceptedDiscardSides later of
    (lhs, rhs) => (L3R6DiscardSideRetained step rest exact retained lhs, rhs)
l3r6AcceptedDiscardSides (QueueRightGeneratedRegistration step rest exact retained later) =
  case l3r6AcceptedDiscardSides later of
    (lhs, rhs) => (lhs, L3R6DiscardSideRetained step rest exact retained rhs)
l3r6AcceptedDiscardSides (MatchLeftWithPendingRight step rest exact retained _ _ _ _ later) =
  case l3r6AcceptedDiscardSides later of
    (lhs, rhs) => (L3R6DiscardSideRetained step rest exact retained lhs, rhs)
l3r6AcceptedDiscardSides (MatchRightWithPendingLeft step rest exact retained _ _ _ _ later) =
  case l3r6AcceptedDiscardSides later of
    (lhs, rhs) => (lhs, L3R6DiscardSideRetained step rest exact retained rhs)
