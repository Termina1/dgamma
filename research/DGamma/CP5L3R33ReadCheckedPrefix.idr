module DGamma.CP5L3R33ReadCheckedPrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R33AppendChecked
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked native prefix from the cursor's actual consumed edges.
public export
0 l3r33ReadCheckedPrefix :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {site : Nat} ->
  {live : GenerationEnvironment Nat} -> {current : L3R15Cursor nameEq keyEq rest end} ->
  L3R17CursorPrefix origin site live current ->
  (word : List (Action Nat Void (const Unit) Unit Void) **
    nativePrefix : Transitions (cutState origin) (cutState current) **
    (L3R7CheckedWord nameEq keyEq word nativePrefix,
      appendTransitions nativePrefix (cutTape current) = cutTape origin))
l3r33ReadCheckedPrefix (L3R17PrefixStart _) = ([] ** NoTransitions ** (L3R7CheckedEnd, Refl))
l3r33ReadCheckedPrefix {nameEq} {keyEq}
  (L3R17PrefixNext (MkL3R15Cursor _ _ (L3R7CheckedNext action tag checked _ tail _)) scanned) =
    case l3r33ReadCheckedPrefix scanned of
      (word ** prior ** (native, split)) =>
        (word ++ [action] **
          appendTransitions prior (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions) **
          (l3r33AppendChecked native (L3R7CheckedNext action tag checked [] NoTransitions L3R7CheckedEnd),
           trans (appendTransitionsAssociative prior
             (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions) tail) split))
