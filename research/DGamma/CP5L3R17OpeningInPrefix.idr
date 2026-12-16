module DGamma.CP5L3R17OpeningInPrefix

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

||| Read the last checked Begin in the selected current generation, if any.
||| A birth or removal at that name clears the marker. This is a physical
||| opening coordinate, not an activation match or a survivor counter.
public export
0 l3r17OpeningInPrefix :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {site : Nat} ->
  {live : GenerationEnvironment Nat} -> {current : L3R15Cursor nameEq keyEq rest end} ->
  Nat -> L3R17CursorPrefix origin site live current -> Maybe Nat
l3r17OpeningInPrefix selected (L3R17PrefixStart _) = Nothing
l3r17OpeningInPrefix {nameEq} selected (L3R17PrefixNext {site = at}
  (MkL3R15Cursor _ _ (L3R7CheckedNext action _ _ _ _ _)) earlier) =
    case action of
      LBegin actor => change actor (Just at) (l3r17OpeningInPrefix selected earlier)
      OInsert actor _ _ => change actor Nothing (l3r17OpeningInPrefix selected earlier)
      ORemove actor => change actor Nothing (l3r17OpeningInPrefix selected earlier)
      _ => l3r17OpeningInPrefix selected earlier
  where
    0 change : Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat
    change actor next prior = case decEq @{nameEq} selected actor of
      Yes _ => next
      No _ => prior
