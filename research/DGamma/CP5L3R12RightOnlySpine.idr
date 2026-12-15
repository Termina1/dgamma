module DGamma.CP5L3R12RightOnlySpine

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12FoldRightNative
import DGamma.CP5L3R12NativeDiscardSegment
import Decidable.Equality

%default total
%unbound_implicits off

||| The right leg may be prepared without examining a single left edge.
||| Its generation bijection and the finished left index are arbitrary.
public export
0 l3r12RightOnlySpine :
  {nameEq : DecEq Nat} -> {mapping : RegistrationGenerationBijection Nat} ->
  {leftEnd, rightFirst, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {right : Transitions rightFirst rightEnd} -> {leftAt, startAt, endAt : Nat} ->
  {leftIndex, startIndex, endIndex : RegistrationIndexState Nat} ->
  L3R12NativeDiscardSegment nameEq startAt startIndex right endAt endIndex
    (the (Transitions rightEnd rightEnd) NoTransitions) ->
  RegistrationTraceCorrespondence nameEq mapping leftAt leftIndex
    (the (Transitions leftEnd leftEnd) NoTransitions) leftIndex
    startAt startIndex right endIndex [] []
l3r12RightOnlySpine right = l3r12FoldRightNative right RegistrationCorrespondenceEnd
