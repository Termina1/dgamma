module DGamma.CP5L3R36CursorPrefixScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R22ExtendLiveScan
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked cursor's exact native split together with an
||| empty-origin stamp scan for the prefix, keeping both on the same tape.
public export
0 l3r36CursorPrefixScan :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {site : Nat} ->
  {live : GenerationEnvironment Nat} -> {current : L3R15Cursor nameEq keyEq rest end} ->
  L3R17CursorPrefix origin site live current ->
  (prior : Transitions (cutState origin) (cutState current) **
    (appendTransitions prior (cutTape current) = cutTape origin,
     GenerationTraceScan nameEq Z [] prior site live))
l3r36CursorPrefixScan (L3R17PrefixStart _) = (NoTransitions ** (Refl, GenerationTraceScanEnd))
l3r36CursorPrefixScan {nameEq} {keyEq}
  (L3R17PrefixNext (MkL3R15Cursor _ _ (L3R7CheckedNext action tag checked _ tail _)) earlier) =
    case l3r36CursorPrefixScan earlier of
      (prior ** (split, stamped)) =>
        case l3r22ExtendLiveScan prior stamped (Fired nameEq keyEq action tag checked) tail of
          (extended ** (appended, _, stepped)) => (extended ** (trans appended split, stepped))
