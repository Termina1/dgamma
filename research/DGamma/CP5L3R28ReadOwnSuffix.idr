module DGamma.CP5L3R28ReadOwnSuffix

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Split one supplied tape at its own checked word cut. Both parts use
||| that tape's edges; no independent prefix tape is an input.
public export
0 l3r28ReadOwnSuffix : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  (lead : List (Action Nat Void (const Unit) Unit Void)) ->
  {suffix : List (Action Nat Void (const Unit) Unit Void)} ->
  {whole : Transitions first end} -> L3R7CheckedWord nameEq keyEq (lead ++ suffix) whole ->
  (cut : SystemState Nat Void (const Unit) Unit Void **
    prefixTape : Transitions first cut ** suffixTape : Transitions cut end **
    (L3R7CheckedWord nameEq keyEq lead prefixTape,
     L3R7CheckedWord nameEq keyEq suffix suffixTape,
     appendTransitions prefixTape suffixTape = whole))
l3r28ReadOwnSuffix {first} {whole} [] native =
  (first ** NoTransitions ** whole ** (L3R7CheckedEnd, native, Refl))
l3r28ReadOwnSuffix {nameEq} {keyEq} {first} (op :: lead)
  (L3R7CheckedNext {middle} _ tag checked _ _ native) =
    case l3r28ReadOwnSuffix lead native of
      (cut ** prior ** tail ** (leadWord, tailWord, exact)) =>
        (cut ** MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq op tag checked) prior ** tail **
          ( L3R7CheckedNext op tag checked lead prior leadWord,
            tailWord,
            cong (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq op tag checked)) exact))
