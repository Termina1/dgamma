module DGamma.CP5L3R21ResidentOwnOpening

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17LocateCursorHead
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect each demanded generation's own checked Begin at ordinal 8,
||| including the actual prefix and current stamp there.
public export
0 l3r21ResidentOwnOpening : (side : Bool) ->
  (live : GenerationEnvironment Nat **
    cut : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
      [LBegin (if side then 2 else 1), LAdvance (if side then 2 else 1)] (DPair.fst (l3r21RetainedReach side)) **
    ( L3R17CursorPrefix (l3r21RetainedCursor side) 8 live cut,
      lookupCurrentGeneration @{the (DecEq Nat) %search} (if side then 2 else 1) live =
        Just (MkRegistrationGeneration (if side then 2 else 1) (if side then 5 else 3)),
      (located : LocatedActionOccurrence (LBegin (if side then 2 else 1)) (cutTape (l3r21RetainedCursor side)) **
        (locatedActionOrdinal located = 8, actionBeforeState located = cutState cut)) ))
l3r21ResidentOwnOpening side = prove side
  where
    0 mark : (order : Bool) ->
      (packet : (live : GenerationEnvironment Nat **
        cut : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
          [LBegin (if order then 2 else 1), LAdvance (if order then 2 else 1)] (DPair.fst (l3r21RetainedReach order)) **
        L3R17CursorPrefix (l3r21RetainedCursor order) 8 live cut)) ->
      (0 found : lookupCurrentGeneration @{the (DecEq Nat) %search} (if order then 2 else 1) (DPair.fst packet) =
        Just (MkRegistrationGeneration (if order then 2 else 1) (if order then 5 else 3))) ->
      (live : GenerationEnvironment Nat **
        cut : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
          [LBegin (if order then 2 else 1), LAdvance (if order then 2 else 1)] (DPair.fst (l3r21RetainedReach order)) **
        ( L3R17CursorPrefix (l3r21RetainedCursor order) 8 live cut,
          lookupCurrentGeneration @{the (DecEq Nat) %search} (if order then 2 else 1) live =
            Just (MkRegistrationGeneration (if order then 2 else 1) (if order then 5 else 3)),
          (located : LocatedActionOccurrence (LBegin (if order then 2 else 1)) (cutTape (l3r21RetainedCursor order)) **
            (locatedActionOrdinal located = 8, actionBeforeState located = cutState cut)) ))
    mark order (live ** cut ** scanned) found = (live ** cut ** (scanned, found, l3r17LocateCursorHead cut scanned))

    0 within : LTE 8 10
    within = LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))))

    0 prove : (order : Bool) ->
      (live : GenerationEnvironment Nat **
        cut : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
          [LBegin (if order then 2 else 1), LAdvance (if order then 2 else 1)] (DPair.fst (l3r21RetainedReach order)) **
        ( L3R17CursorPrefix (l3r21RetainedCursor order) 8 live cut,
          lookupCurrentGeneration @{the (DecEq Nat) %search} (if order then 2 else 1) live =
            Just (MkRegistrationGeneration (if order then 2 else 1) (if order then 5 else 3)),
          (located : LocatedActionOccurrence (LBegin (if order then 2 else 1)) (cutTape (l3r21RetainedCursor order)) **
            (locatedActionOrdinal located = 8, actionBeforeState located = cutState cut)) ))
    prove False = mark False (l3r21ExactCut 8 (l3r21RetainedCursor False) within) Refl
    prove True = mark True (l3r21ExactCut 8 (l3r21RetainedCursor True) within) Refl
