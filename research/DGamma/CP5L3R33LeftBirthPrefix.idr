module DGamma.CP5L3R33LeftBirthPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33AppendChecked
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Preserve the exact R21 own birth cut and read the earlier five native
||| edges, with no new run or comparison of proof-valued tapes.
public export
0 l3r33LeftBirthPrefix :
  (prior : Transitions (MkSystemState () emptyContext) (cutState (DPair.fst (DPair.snd (l3r21BirthCut True)))) **
    (L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
       [OInsert 0 Root (l3r7FixtureComponent 1), OInsert 4 Root (l3r7FixtureComponent 2), LBegin 4, LAdvance 4, LBegin 0] prior,
     appendTransitions prior (cutTape (DPair.fst (DPair.snd (l3r21BirthCut True)))) =
       DPair.fst (DPair.snd (l3r21RetainedReach True))))
l3r33LeftBirthPrefix = exact (DPair.snd (DPair.snd (l3r21BirthCut True)))
  where
    0 assoc : {a : Type} -> (xs, ys, zs : List a) -> (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
    assoc [] _ _ = Refl
    assoc (x :: xs) ys zs = cong (x ::) (assoc xs ys zs)

    0 snocLength : {a : Type} -> (xs : List a) -> (x : a) -> length (xs ++ [x]) = S (length xs)
    snocLength [] _ = Refl
    snocLength (_ :: xs) next = cong S (snocLength xs next)

    0 takeAll : {a : Type} -> (xs, ys : List a) -> take (length xs) (xs ++ ys) = xs
    takeAll [] _ = Refl
    takeAll (x :: xs) ys = cong (x ::) (takeAll xs ys)

    0 read : {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
      {end : SystemState Nat Void (const Unit) Unit Void} ->
      {origin : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) ops end} ->
      {site : Nat} -> {live : GenerationEnvironment Nat} ->
      {current : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) rest end} ->
      L3R17CursorPrefix origin site live current ->
      (word : List (Action Nat Void (const Unit) Unit Void) **
        prior : Transitions (cutState origin) (cutState current) **
        (L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) word prior,
         appendTransitions prior (cutTape current) = cutTape origin, word ++ rest = ops, length word = site))
    read (L3R17PrefixStart _) = ([] ** NoTransitions ** (L3R7CheckedEnd, Refl, Refl, Refl))
    read (L3R17PrefixNext (MkL3R15Cursor _ _ (L3R7CheckedNext action tag checked rest tail _)) scanned) =
      case read scanned of
        (word ** prior ** (native, split, actionSplit, lengthEq)) =>
          (word ++ [action] ** appendTransitions prior (MoreTransitions
            (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) action tag checked) NoTransitions) **
            (l3r33AppendChecked native (L3R7CheckedNext action tag checked [] NoTransitions L3R7CheckedEnd),
             trans (appendTransitionsAssociative prior (MoreTransitions
               (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) action tag checked) NoTransitions) tail) split,
             trans (assoc word [action] rest) actionSplit, trans (snocLength word action) (cong S lengthEq)))

    0 exact : {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
      {end : SystemState Nat Void (const Unit) Unit Void} ->
      {origin : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) ops end} ->
      {site : Nat} -> {live : GenerationEnvironment Nat} ->
      {current : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) rest end} ->
      L3R17CursorPrefix origin site live current ->
      (prior : Transitions (cutState origin) (cutState current) **
        (L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (take site ops) prior,
          appendTransitions prior (cutTape current) = cutTape origin))
    exact {ops} {rest} scanned = case read scanned of
      (word ** prior ** (native, split, actionSplit, lengthEq)) =>
        (prior ** (replace {p = \ws => L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) ws prior}
          (trans (sym (takeAll word rest)) (trans (cong (take (length word)) actionSplit) (cong (\n => take n ops) lengthEq))) native, split))
