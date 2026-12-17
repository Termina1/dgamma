module DGamma.R250NativeParentRow

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual endpoint shared by the checked native tapes has only one
||| non-root row. Project the parent through the observed lookup equality.
public export
0 r250NativeParentRow : (actor : Nat) -> (row : Fiber Nat R45Key R45Value Unit String) ->
  lookupFiber @{r45NameEq} actor (registry (r250Cut 12)) = Just row ->
  fiberParent row = (if actor == 3 then ChildOf 0 else Root)
r250NativeParentRow Z row found = cong fiberParent (justInjective (sym found))
r250NativeParentRow (S Z) row found = cong fiberParent (justInjective (sym found))
r250NativeParentRow (S (S Z)) row found = cong fiberParent (justInjective (sym found))
r250NativeParentRow (S (S (S Z))) row found = cong fiberParent (justInjective (sym found))
r250NativeParentRow (S (S (S (S farther)))) row found = case found of Refl impossible
