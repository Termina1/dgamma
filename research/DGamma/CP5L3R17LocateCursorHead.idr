module DGamma.CP5L3R17LocateCursorHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17PrefixSplit
import Decidable.Equality

%default total
%unbound_implicits off

||| The cursor's head is an R10/CP3-style actual occurrence on the original
||| tape, at the exact scan ordinal and the same parent lookup cut.
public export
0 l3r17LocateCursorHead :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {site : Nat} ->
  {live : GenerationEnvironment Nat} -> {action : Action Nat Void (const Unit) Unit Void} ->
  (current : L3R15Cursor nameEq keyEq (action :: rest) end) ->
  L3R17CursorPrefix origin site live current ->
  (occurrence : LocatedActionOccurrence action (cutTape origin) **
    (locatedActionOrdinal occurrence = site, actionBeforeState occurrence = cutState current))
l3r17LocateCursorHead {nameEq} {keyEq}
  (MkL3R15Cursor source _ (L3R7CheckedNext {middle} action tag checked _ tail _)) scanned =
    case l3r17PrefixSplit scanned of
      (earlier ** (split, ordinal)) =>
        (MkLocatedActionOccurrence source middle earlier (Fired nameEq keyEq action tag checked) tail Refl split **
          (ordinal, Refl))
