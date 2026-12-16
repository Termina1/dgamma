module DGamma.CP5L3R17PrefixSplit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover the literal native split underlying a cursor scan, including the
||| equality between the scan coordinate and the actual prefix length.
public export
0 l3r17PrefixSplit :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {site : Nat} ->
  {live : GenerationEnvironment Nat} -> {current : L3R15Cursor nameEq keyEq rest end} ->
  L3R17CursorPrefix origin site live current ->
  (nativePrefix : Transitions (cutState origin) (cutState current) **
    (appendTransitions nativePrefix (cutTape current) = cutTape origin, transitionCount nativePrefix = site))
l3r17PrefixSplit (L3R17PrefixStart _) = (NoTransitions ** (Refl, Refl))
l3r17PrefixSplit {nameEq} {keyEq} (L3R17PrefixNext
  (MkL3R15Cursor _ _ (L3R7CheckedNext action tag checked _ tail _)) scanned) =
    case l3r17PrefixSplit scanned of
      (earlier ** (split, count)) =>
        (appendTransitions earlier (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions) **
          (trans (appendTransitionsAssociative earlier
            (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions) tail) split,
            trans (oneMore earlier (Fired nameEq keyEq action tag checked)) (cong S count)))
  where
    0 oneMore : {first, middle, last : SystemState Nat Void (const Unit) Unit Void} ->
      (earlier : Transitions first middle) -> (edge : Transition middle last) ->
      transitionCount (appendTransitions earlier (MoreTransitions edge NoTransitions)) = S (transitionCount earlier)
    oneMore NoTransitions _ = Refl
    oneMore (MoreTransitions _ rest) edge = cong S (oneMore rest edge)
