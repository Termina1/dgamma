module DGamma.R249R189OriginalRows

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native original endpoint: every present fiber has the same empty
||| component and is a root. There are exactly the two active names.
public export
0 r249R189OriginalRows :
  (((actor : Nat) -> (row : Fiber Nat R45Key R45Value Unit String) ->
    lookupFiber @{r45NameEq} actor (registry (restoredIndependentState 6)) = Just row ->
    (fiberComponent row = r45Child, fiberParent row = Root)),
   ((actor : Nat) -> supportedActiveAt @{r45NameEq} actor (restoredIndependentState 6) = (actor == 0 || actor == 1)))
r249R189OriginalRows = (shape, active)
  where
    0 shape : (actor : Nat) -> (row : Fiber Nat R45Key R45Value Unit String) ->
      lookupFiber @{r45NameEq} actor (registry (restoredIndependentState 6)) = Just row ->
      (fiberComponent row = r45Child, fiberParent row = Root)
    shape Z row read = case justInjective read of Refl => (Refl, Refl)
    shape (S Z) row read = case justInjective read of Refl => (Refl, Refl)
    shape (S (S later)) row read = case read of Refl impossible

    0 active : (actor : Nat) -> supportedActiveAt @{r45NameEq} actor (restoredIndependentState 6) = (actor == 0 || actor == 1)
    active Z = Refl
    active (S Z) = Refl
    active (S (S later)) = Refl
