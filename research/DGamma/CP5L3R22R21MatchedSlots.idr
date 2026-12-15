module DGamma.CP5L3R22R21MatchedSlots

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17PendingSlot
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21ExactMatch
import DGamma.CP5L3R22R21MatchedSources
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingMatch
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the real retained pair, independently checked native pending suffixes
||| give slot 0 and protocol tag 2 on both exact matched sources. Neither
||| fact is inferred from the matched scanner position.
public export
0 l3r22R21MatchedSlots : (fromRight : Bool) ->
  ( (yielded : ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 3)
      (beforeBirth (cutL (l3r22R21ExactMatch fromRight))) ** (L3R17PendingSlot yielded 0, yieldTag yielded = 2)),
    (yielded : ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 3)
      (beforeBirth (cutR (l3r22R21ExactMatch fromRight))) ** (L3R17PendingSlot yielded 0, yieldTag yielded = 2)) )
l3r22R21MatchedSlots fromRight =
  ( replace {p = YieldAt} (sym (fst (l3r22R21MatchedSources fromRight))) (nativeAt False),
    replace {p = YieldAt} (sym (snd (l3r22R21MatchedSources fromRight))) (nativeAt True) )
  where
    YieldAt : SystemState Nat Void (const Unit) Unit Void -> Type
    YieldAt state =
      (yielded : ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 3) state **
        (L3R17PendingSlot yielded 0, yieldTag yielded = 2))

    0 nativeAt : (side : Bool) -> YieldAt (cutState (birthCursor (l3r21NativeBirth side)))
    nativeAt side = (birthYield (l3r21NativeBirth side) ** (nativeSlot (l3r21NativeBirth side), nativeYieldTag (l3r21NativeBirth side)))
