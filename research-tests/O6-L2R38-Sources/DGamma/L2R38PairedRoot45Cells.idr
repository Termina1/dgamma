module DGamma.L2R38PairedRoot45Cells

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38PairedRoot4Frame
import DGamma.L2R38ActualRoot45
import DGamma.L2R38Root45Cells
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Endpoint observations for the constituent which owns the support
||| state: AB after both actual checked continuations.
export
0 originalRoot45Cells : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) -> Root45Cells (afterOriginalLeaf (root5InRoot45 step5))
originalRoot45Cells run step5 = observeRoot5Life (originalRoot4Frame run) (originalLeaf (root5InRoot45 step5))

||| Independently reached BA endpoint; all cells are obtained from its
||| own Root4 and Root5 checks.
export
0 reachedRoot45Cells : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) -> Root45Cells (afterReachedLeaf (root5InRoot45 step5))
reachedRoot45Cells run step5 = observeRoot5Life (reachedRoot4Frame run) (reachedLeaf (root5InRoot45 step5))
