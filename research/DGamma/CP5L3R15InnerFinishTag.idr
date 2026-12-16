module DGamma.CP5L3R15InnerFinishTag

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R15CursorTag
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15ChildThreeCursor
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| One actual LAdvance tag read at its structurally named native cut.
public export
0 l3r15InnerFinishTag : (side : Bool) -> l3r15CursorTag (l3r15PopCursor (l3r15PopCursor (l3r15ChildThreeCursor side))) = LFinishTag
l3r15InnerFinishTag False = Refl
l3r15InnerFinishTag True = Refl
