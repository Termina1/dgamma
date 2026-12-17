module DGamma.CP5L3R17CrossedChildOneTailObserved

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
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17ReadLiveTail
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect each original's actual suffix after the Child1 birth. Only
||| presence is observed here; the static frame and control are not read in.
public export
0 l3r17CrossedChildOneTailObserved : (side : Bool) ->
  isJust (l3r17ReadLiveTail (the (DecEq Nat) %search) 1
    (cutTape (l3r15PopCursor (l3r15ChildOneCursor side)))) = True
l3r17CrossedChildOneTailObserved False = Refl
l3r17CrossedChildOneTailObserved True = Refl
