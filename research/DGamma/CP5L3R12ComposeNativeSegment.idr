module DGamma.CP5L3R12ComposeNativeSegment

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12NativeDiscardSegment
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose unary segments at the same actual dependent suffix. This is
||| stronger than joining raw word plans: the entire remaining tape agrees.
public export
0 l3r12ComposeNativeSegment : {nameEq : DecEq Nat} ->
  {first, cut, last, end : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first end} -> {atCut : Transitions cut end} -> {atLast : Transitions last end} ->
  {startAt, cutAt, lastAt : Nat} -> {startIndex, cutIndex, lastIndex : RegistrationIndexState Nat} ->
  L3R12NativeDiscardSegment nameEq startAt startIndex tape cutAt cutIndex atCut ->
  L3R12NativeDiscardSegment nameEq cutAt cutIndex atCut lastAt lastIndex atLast ->
  L3R12NativeDiscardSegment nameEq startAt startIndex tape lastAt lastIndex atLast
l3r12ComposeNativeSegment L3R12NativeEnd second = second
l3r12ComposeNativeSegment (L3R12NativeSkip action edge tail exact ordinary segment) second =
  L3R12NativeSkip action edge tail exact ordinary (l3r12ComposeNativeSegment segment second)
l3r12ComposeNativeSegment (L3R12NativeDrop edge tail exact discard segment) second =
  L3R12NativeDrop edge tail exact discard (l3r12ComposeNativeSegment segment second)
