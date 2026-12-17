module DGamma.CP5L3R12FoldLeftNative

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12NativeDiscardSegment
import Decidable.Equality

%default total
%unbound_implicits off

||| Prefix a checked continuation, in particular the separately built right
||| spine, by an exact left native segment. No right edge is reclassified.
public export
0 l3r12FoldLeftNative :
  {nameEq : DecEq Nat} -> {mapping : RegistrationGenerationBijection Nat} ->
  {leftFirst, leftCut, leftEnd, rightFirst, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {suffix : Transitions leftCut leftEnd} -> {rightAt, startAt, cutAt : Nat} ->
  {rightIndex, rightFinalIndex, startIndex, cutIndex, leftFinalIndex : RegistrationIndexState Nat} ->
  {pendingL, pendingR : List (RegistrationEvent Nat Void Unit Void (const Unit))} ->
  L3R12NativeDiscardSegment nameEq startAt startIndex left cutAt cutIndex suffix ->
  RegistrationTraceCorrespondence nameEq mapping cutAt cutIndex suffix leftFinalIndex
    rightAt rightIndex right rightFinalIndex pendingL pendingR ->
  RegistrationTraceCorrespondence nameEq mapping startAt startIndex left leftFinalIndex
    rightAt rightIndex right rightFinalIndex pendingL pendingR
l3r12FoldLeftNative L3R12NativeEnd continuation = continuation
l3r12FoldLeftNative (L3R12NativeSkip action edge tail exact ordinary segment) continuation =
  SkipLeftNonRegistration action edge tail exact ordinary (l3r12FoldLeftNative segment continuation)
l3r12FoldLeftNative (L3R12NativeDrop edge tail exact discard segment) continuation =
  DiscardLeftDeletedRegistration edge tail exact discard (l3r12FoldLeftNative segment continuation)
