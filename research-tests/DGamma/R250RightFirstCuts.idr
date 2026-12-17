module DGamma.R250RightFirstCuts

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Explicit candidates for the three proper right-first suffix cuts.
||| No endpoint equivalence is inferred from this registry construction.
public export
r250RightFirstCut : Nat -> SystemState Nat R45Key R45Value Unit String
r250RightFirstCut Z = r250Cut 8
r250RightFirstCut (S Z) = MkSystemState ()
  (replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))
    (registry (r250Cut 8)))
r250RightFirstCut (S (S Z)) = MkSystemState ()
  (replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))
    (registry (r250Cut 8)))
r250RightFirstCut (S (S (S Z))) = MkSystemState ()
  (replaceBinding @{r45NameEq} 1 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))
    (replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))
      (registry (r250Cut 8))))
r250RightFirstCut (S (S (S (S farther)))) = r250Cut 12
