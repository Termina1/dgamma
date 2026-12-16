module DGamma.CP5L3R12PairExternalWords

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12ExternalInputWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Pair two native projections of the same ordinal-tagged external word.
||| The internal steps may differ; every match uses actual root-rule proofs.
public export
0 l3r12PairExternalWords : {nameEq : DecEq Nat} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {leftAt, rightAt : Nat} -> {events : List (Nat, Action Nat Void (const Unit) Unit Void)} ->
  L3R12ExternalInputWord nameEq leftAt left events -> L3R12ExternalInputWord nameEq rightAt right events ->
  SameExternalOrchestration nameEq left right
l3r12PairExternalWords (L3R12ExternalSkip edge tail internal later) right =
  SkipLeftInternal edge tail internal (l3r12PairExternalWords later right)
l3r12PairExternalWords left (L3R12ExternalSkip edge tail internal later) =
  SkipRightInternal edge tail internal (l3r12PairExternalWords left later)
l3r12PairExternalWords L3R12ExternalEnd L3R12ExternalEnd = SameExternalOrchestrationEnd
l3r12PairExternalWords (L3R12ExternalKeep action leftEdge leftTail leftRoot leftExact leftLater)
  (L3R12ExternalKeep _ rightEdge rightTail rightRoot rightExact rightLater) =
  MatchExternalInput action leftEdge leftTail leftRoot rightEdge rightTail rightRoot leftExact rightExact
    (l3r12PairExternalWords leftLater rightLater)
