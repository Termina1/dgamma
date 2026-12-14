module DGamma.CP5L3R7CheckedWordCapital

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native word evidence gives the exact production dictionary alignment and
||| Definition-69 totality at every actual actor cut. No declared provision
||| can require a value when the key is Void.
export
0 l3r7CheckedWordCapital :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {tape : Transitions first end} -> L3R7CheckedWord nameEq keyEq word tape ->
  (AlignedTransitions Nat Void Unit Void (const Unit) nameEq keyEq tape,
   TraceComponentsTotal nameEq keyEq tape)
l3r7CheckedWordCapital L3R7CheckedEnd = (AlignedEnd, TraceComponentsTotalEnd)
l3r7CheckedWordCapital {nameEq} {keyEq}
  (L3R7CheckedNext {before} {middle} action tag checked later tail nativeTail) =
    case l3r7CheckedWordCapital nativeTail of
      (aligned, totality) => (AlignedStep action tag checked tail aligned,
        TraceComponentsTotalStep (Fired {before} {afterState = middle} nameEq keyEq action tag checked)
          tail (\_, _, _, key, _ => absurd key) totality)
