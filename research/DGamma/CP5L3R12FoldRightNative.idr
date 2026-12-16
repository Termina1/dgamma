module DGamma.CP5L3R12FoldRightNative

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12NativeDiscardSegment
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend an already checked correspondence backwards across a right-only
||| native segment, preserving the left witness, both queues and final indexes.
public export
0 l3r12FoldRightNative :
  {nameEq : DecEq Nat} -> {mapping : RegistrationGenerationBijection Nat} ->
  {leftFirst, leftEnd, rightFirst, rightCut, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {suffix : Transitions rightCut rightEnd} -> {leftAt, startAt, cutAt : Nat} ->
  {leftIndex, leftFinalIndex, startIndex, cutIndex, rightFinalIndex : RegistrationIndexState Nat} ->
  {pendingL, pendingR : List (RegistrationEvent Nat Void Unit Void (const Unit))} ->
  L3R12NativeDiscardSegment nameEq startAt startIndex right cutAt cutIndex suffix ->
  RegistrationTraceCorrespondence nameEq mapping leftAt leftIndex left leftFinalIndex
    cutAt cutIndex suffix rightFinalIndex pendingL pendingR ->
  RegistrationTraceCorrespondence nameEq mapping leftAt leftIndex left leftFinalIndex
    startAt startIndex right rightFinalIndex pendingL pendingR
l3r12FoldRightNative L3R12NativeEnd continuation = continuation
l3r12FoldRightNative (L3R12NativeSkip action edge tail exact ordinary segment) continuation =
  SkipRightNonRegistration action edge tail exact ordinary (l3r12FoldRightNative segment continuation)
l3r12FoldRightNative (L3R12NativeDrop edge tail exact discard segment) continuation =
  DiscardRightDeletedRegistration edge tail exact discard (l3r12FoldRightNative segment continuation)
