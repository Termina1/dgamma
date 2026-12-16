module DGamma.L2R38PairedRoot4Frame

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Release
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36PlacedPair
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root4Frame
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the original AB constituent and its checked suffix license
||| this frame; it cannot take the reached BA suffix or BA cells.
export
0 originalRoot4Frame : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  Root4Frame aCut (afterOriginalLeaf (root4Appended run))
originalRoot4Frame run = observeRoot4Life
  (originalFinishedRegistry (root4PriorPlacement run)) (originalLeaf (root4Appended run))

||| Only the returned BA constituent indexes this frame, including the
||| Child3 cells from its actual prior R36 placement, not the AB cells.
export
0 reachedRoot4Frame : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  Root4Frame (childBAEnd run) (afterReachedLeaf (root4Appended run))
reachedRoot4Frame run = observeRoot4Life
  {before = childBAEnd run} {after = afterReachedLeaf (root4Appended run)}
  (actualFinishedRegistry (root4PriorPlacement run)) (reachedLeaf (root4Appended run))
