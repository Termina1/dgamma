module DGamma.CP5L3R21NativeBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17PendingSlot
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21BirthSource
import DGamma.CP5L3R21BirthYield
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native 1@3 and 2@5, both under Root0@0 with the authentic pending
||| program slot zero. Neither final registry nor renaming is an input.
public export
0 l3r21NativeBirth : (side : Bool) ->
  L3R17GeneratedBirth l3r14CrossedProtocol (l3r21RetainedCursor side)
    (if side then 2 else 1) (if side then 5 else 3) 0 0 0 2 (l3r7FixtureComponent 3)
l3r21NativeBirth side = MkL3R17GeneratedBirth _
  (DPair.fst (DPair.snd (l3r21BirthCut side))) (DPair.fst (l3r21BirthCut side))
  (DPair.snd (DPair.snd (l3r21BirthCut side))) (parentHere side) (earlier side)
  (l3r21BirthYield side) (MkL3R17PendingSlot [] Refl Refl) Refl
  where
    0 parentHere : (order : Bool) -> lookupCurrentGeneration @{the (DecEq Nat) %search}
      0 (DPair.fst (l3r21BirthCut order)) = Just (MkRegistrationGeneration 0 0)
    parentHere False = Refl
    parentHere True = Refl

    0 earlier : (order : Bool) -> LT 0 (if order then 5 else 3)
    earlier False = LTESucc LTEZero
    earlier True = LTESucc LTEZero
