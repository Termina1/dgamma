module DGamma.CP5L3R14CrossedChildThreeCell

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

||| Source at the actual Child3 yield is immediately after Child1's Begin.
||| The complete Reloading list is still the declared program.
public export
0 l3r14CrossedChildThreeCell : (side : Bool) -> l3r14CrossedYieldCell side 8 1 =
  Just (MkFiber (l3r7FixtureComponent 1) (ChildOf 0) False emptyOwned
    (Reloading (componentProgram (l3r7FixtureComponent 1)) id EmptyView))
l3r14CrossedChildThreeCell False = Refl
l3r14CrossedChildThreeCell True = Refl
