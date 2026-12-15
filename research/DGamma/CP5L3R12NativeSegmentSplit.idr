module DGamma.CP5L3R12NativeSegmentSplit

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12NativeDiscardSegment
import Decidable.Equality

%default total
%unbound_implicits off

||| Expose the native prefix and its recombination with the very suffix
||| indexed by the segment. This equality is about transitions, not actions.
public export
0 l3r12NativeSegmentSplit : {nameEq : DecEq Nat} ->
  {first, cut, end : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first end} -> {suffix : Transitions cut end} ->
  {startAt, cutAt : Nat} -> {startIndex, cutIndex : RegistrationIndexState Nat} ->
  L3R12NativeDiscardSegment nameEq startAt startIndex tape cutAt cutIndex suffix ->
  (earlier : Transitions first cut ** appendTransitions earlier suffix = tape)
l3r12NativeSegmentSplit L3R12NativeEnd = (NoTransitions ** Refl)
l3r12NativeSegmentSplit (L3R12NativeSkip action edge tail exact ordinary segment) =
  case l3r12NativeSegmentSplit segment of
    (earlier ** split) => (MoreTransitions edge earlier ** cong (MoreTransitions edge) split)
l3r12NativeSegmentSplit (L3R12NativeDrop edge tail exact discard segment) =
  case l3r12NativeSegmentSplit segment of
    (earlier ** split) => (MoreTransitions edge earlier ** cong (MoreTransitions edge) split)
