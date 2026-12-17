module DGamma.CP5L3R20FixtureNativeOpenings

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17ChildOnePrefix
import DGamma.CP5L3R17ChildTwoPrefix
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R20NativeOpening
import DGamma.CP5L3R20PriorOpenings
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native Begin 0@0 at physical edge 1 and Begin 1@2 at edge 7, on
||| either original. Both are episode zero of their own generation.
public export
0 l3r20FixtureNativeOpenings : (side : Bool) ->
  ( L3R20NativeOpening (l3r15FixtureCursor side) 0 0 1 0,
    L3R20NativeOpening (l3r15FixtureCursor side) 1 2 7 0 )
l3r20FixtureNativeOpenings side =
  ( MkL3R20NativeOpening _ (l3r15PopCursor (l3r15FixtureCursor side))
      [(0, MkRegistrationGeneration 0 0)]
      (L3R17PrefixNext (l3r15FixtureCursor side) (L3R17PrefixStart (l3r15FixtureCursor side))) Refl
      (nonOpening (MkRegistrationGeneration 0 0) (l3r15FixtureCursor side)
        (L3R17PrefixStart (l3r15FixtureCursor side)) Refl),
    MkL3R20NativeOpening _
      (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side))))
      [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2), (2, MkRegistrationGeneration 2 4)]
      (L3R17PrefixNext (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side)))
        (L3R17PrefixNext (l3r15PopCursor (l3r15ChildTwoCursor side))
          (L3R17PrefixNext (l3r15ChildTwoCursor side) (l3r17ChildTwoPrefix side)))) Refl childRank )
  where
    0 notBegin : Action Nat Void (const Unit) Unit Void -> Bool
    notBegin (LBegin _) = False
    notBegin _ = True

    0 nonOpening :
      {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
      {end : SystemState Nat Void (const Unit) Unit Void} ->
      {origin : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) ops end} ->
      {at : Nat} -> {live : GenerationEnvironment Nat} ->
      {action : Action Nat Void (const Unit) Unit Void} ->
      (stamp : RegistrationGeneration Nat) ->
      (cursor : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) (action :: rest) end) ->
      (earlier : L3R17CursorPrefix origin at live cursor) ->
      notBegin action = True ->
      l3r20PriorOpenings stamp (L3R17PrefixNext cursor earlier) = l3r20PriorOpenings stamp earlier
    nonOpening _ (MkL3R15Cursor _ _ (L3R7CheckedNext (OInsert _ _ _) _ _ _ _ _)) _ _ = Refl
    nonOpening _ (MkL3R15Cursor _ _ (L3R7CheckedNext (ORetire _) _ _ _ _ _)) _ _ = Refl
    nonOpening _ (MkL3R15Cursor _ _ (L3R7CheckedNext (ORemove _) _ _ _ _ _)) _ _ = Refl
    nonOpening _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LAdvance _) _ _ _ _ _)) _ _ = Refl
    nonOpening _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LDivert _) _ _ _ _ _)) _ _ = Refl
    nonOpening _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LLeave _) _ _ _ _ _)) _ _ = Refl
    nonOpening _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LUnload _) _ _ _ _ _)) _ _ = Refl
    nonOpening _ (MkL3R15Cursor _ _ (L3R7CheckedNext (LBegin _) _ _ _ _ _)) _ Refl impossible

    0 foreignRoot :
      {ops, rest : List (Action Nat Void (const Unit) Unit Void)} ->
      {end : SystemState Nat Void (const Unit) Unit Void} ->
      {origin : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) ops end} ->
      {at : Nat} ->
      (cursor : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) (LBegin 0 :: rest) end) ->
      (earlier : L3R17CursorPrefix origin at [(0, MkRegistrationGeneration 0 0)] cursor) ->
      l3r20PriorOpenings (MkRegistrationGeneration 1 2) (L3R17PrefixNext cursor earlier) =
        l3r20PriorOpenings (MkRegistrationGeneration 1 2) earlier
    foreignRoot (MkL3R15Cursor _ _ (L3R7CheckedNext (LBegin _) _ _ _ _ _)) _ = Refl

    0 childRank : l3r20PriorOpenings (MkRegistrationGeneration 1 2)
      (L3R17PrefixNext (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side)))
        (L3R17PrefixNext (l3r15PopCursor (l3r15ChildTwoCursor side))
          (L3R17PrefixNext (l3r15ChildTwoCursor side) (l3r17ChildTwoPrefix side)))) = 0
    childRank =
      trans (nonOpening (MkRegistrationGeneration 1 2)
        (l3r15PopCursor (l3r15PopCursor (l3r15ChildTwoCursor side)))
        (L3R17PrefixNext (l3r15PopCursor (l3r15ChildTwoCursor side))
          (L3R17PrefixNext (l3r15ChildTwoCursor side) (l3r17ChildTwoPrefix side))) Refl)
      (trans (nonOpening (MkRegistrationGeneration 1 2) (l3r15PopCursor (l3r15ChildTwoCursor side))
        (L3R17PrefixNext (l3r15ChildTwoCursor side) (l3r17ChildTwoPrefix side)) Refl)
      (trans (nonOpening (MkRegistrationGeneration 1 2) (l3r15ChildTwoCursor side) (l3r17ChildTwoPrefix side) Refl)
      (trans (nonOpening (MkRegistrationGeneration 1 2) (l3r15PopCursor (l3r15ChildOneCursor side))
        (L3R17PrefixNext (l3r15ChildOneCursor side) (l3r17ChildOnePrefix side)) Refl)
      (trans (nonOpening (MkRegistrationGeneration 1 2) (l3r15ChildOneCursor side) (l3r17ChildOnePrefix side) Refl)
      (trans (foreignRoot (l3r15PopCursor (l3r15FixtureCursor side))
        (L3R17PrefixNext (l3r15FixtureCursor side) (L3R17PrefixStart (l3r15FixtureCursor side))))
        (nonOpening (MkRegistrationGeneration 1 2) (l3r15FixtureCursor side)
          (L3R17PrefixStart (l3r15FixtureCursor side)) Refl))))))
