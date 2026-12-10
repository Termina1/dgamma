module DGamma.L2R38ActualBAChild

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
import DGamma.L2R38ActualRoot4
import DGamma.L2R38Root4Frame
import DGamma.L2R38PairedRoot4Frame
import Data.DPair
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A nonvacuous observation of active Child3 at parent0 on the actual
||| BA branch after Root4's checked Finish. Keep the paired trajectory
||| in the result so the BA endpoint cannot mean a substituted state.
export
0 actualBAKeepsActiveChild :
  (aCut : SystemState Nat Bool (\key => Unit) Unit String **
   original : Transitions (siblingState 0) aCut **
   run : ReturnedRoot4At original **
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} 3 (registry (afterReachedLeaf (root4Appended run))) =
       Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView)))
actualBAKeepsActiveChild = case actualRoot4Exact of
  (aCut ** original ** run) => (aCut ** original ** run ** childAcrossRoot4 (reachedRoot4Frame run))
