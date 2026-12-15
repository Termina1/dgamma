module DGamma.CP5L3R15ChildTwoSource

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

||| One actual parent snapshot of the structural birth cursor. This equality
||| retains the complete pending program, table, and accumulated undo.
public export
0 l3r15ChildTwoSource : (side : Bool) ->
  lookupFiber @{the (DecEq Nat) %search} 0 (registry (cutState (l3r15ChildTwoCursor side))) =
  Just (MkFiber (l3r7FixtureComponent 0) Root False
    (restrictOwnedPreservingOrder @{the (DecEq Void) %search} emptySpec (ownedValues (the (OwnedTable Void (const Unit) emptySpec) emptyOwned)))
    (Reloading (drop 1 (componentProgram (l3r7FixtureComponent 0)))
      (pushLocalUndo @{the (DecEq Void) %search} emptySpec id id) EmptyView))
l3r15ChildTwoSource False = Refl
l3r15ChildTwoSource True = Refl
