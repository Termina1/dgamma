module DGamma.CP5L3R14CrossedChildOneCell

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

||| Site 2 is immediately after the actual root Begin on each tape.
public export
0 l3r14CrossedChildOneCell : (side : Bool) -> l3r14CrossedYieldCell side 2 0 =
  Just (MkFiber (l3r7FixtureComponent 0) Root False emptyOwned
    (Reloading (componentProgram (l3r7FixtureComponent 0)) id EmptyView))
l3r14CrossedChildOneCell False = Refl
l3r14CrossedChildOneCell True = Refl
