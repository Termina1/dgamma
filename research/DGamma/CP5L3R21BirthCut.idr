module DGamma.CP5L3R21BirthCut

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

||| The generated insertion cut on each original, from the native prefix
||| scanner. The child name, birth coordinate and actual suffix are indexed.
public export
0 l3r21BirthCut : (side : Bool) ->
  (live : GenerationEnvironment Nat **
    cut : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (OInsert (if side then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3) ::
        drop (if side then 6 else 4) (l3r21RetainedWord side)) (DPair.fst (l3r21RetainedReach side)) **
    L3R17CursorPrefix (l3r21RetainedCursor side) (if side then 5 else 3) live cut)
l3r21BirthCut False = l3r21ExactCut 3 (l3r21RetainedCursor False) (LTESucc (LTESucc (LTESucc LTEZero)))
l3r21BirthCut True = l3r21ExactCut 5 (l3r21RetainedCursor True)
  (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))
