module DGamma.CP5L3R17CrossedChildOneFramed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17CrossedChildOneLiveTail
import DGamma.CP5L3R17FrameGeneratedBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LiveTail
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Derive (rather than test) both static fields of the actual final 1@2
||| cell from its own insertion across all sixteen following edges.
public export
0 l3r17CrossedChildOneFramed : (side : Bool) ->
  (finalCell : Fiber Nat Void (const Unit) Unit Void **
    ( lookupFiber @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side))) = Just finalCell,
      fiberComponent finalCell = l3r7FixtureComponent 1, fiberParent finalCell = ChildOf 0 ))
l3r17CrossedChildOneFramed side = l3r17FrameGeneratedBirth
  (l3r17ChildOneBirth side) (l3r17CrossedChildOneLiveTail side)
