module DGamma.CP5L3R21BirthPredecessor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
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

||| Inspect the exact predecessor of each generated Insert: both native
||| words put Root0's successful Begin immediately before the birth.
public export
0 l3r21BirthPredecessor : (side : Bool) ->
  (live : GenerationEnvironment Nat **
    cut : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (LBegin 0 :: OInsert (if side then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3) ::
        drop (if side then 6 else 4) (l3r21RetainedWord side)) (DPair.fst (l3r21RetainedReach side)) **
    L3R17CursorPrefix (l3r21RetainedCursor side) (if side then 4 else 2) live cut)
l3r21BirthPredecessor False = l3r21ExactCut 2 (l3r21RetainedCursor False) (LTESucc (LTESucc LTEZero))
l3r21BirthPredecessor True = l3r21ExactCut 4 (l3r21RetainedCursor True)
  (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))
