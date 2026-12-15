module DGamma.CP5L3R14CrossedChildTwoCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedEdgeReadback
import DGamma.CP5L3R14CrossedYieldCell
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Site 4 follows the real first root iteration: the second declared step
||| now heads the actual residual program, with the first undo accumulated.
public export
0 l3r14CrossedChildTwoCell : (side : Bool) -> l3r14CrossedYieldCell side 4 0 =
  Just (MkFiber (l3r7FixtureComponent 0) Root False
    (restrictOwnedPreservingOrder @{the (DecEq Void) %search} emptySpec (ownedValues (the (OwnedTable Void (const Unit) emptySpec) emptyOwned)))
    (Reloading (drop 1 (componentProgram (l3r7FixtureComponent 0)))
      (pushLocalUndo @{the (DecEq Void) %search} emptySpec id id) EmptyView))
l3r14CrossedChildTwoCell False = Refl
l3r14CrossedChildTwoCell True = Refl
