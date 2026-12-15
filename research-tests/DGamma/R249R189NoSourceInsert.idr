module DGamma.R249R189NoSourceInsert

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| There is neither a third physical insert nor a child insert anywhere
||| on the native source. These exclusions account only for registrations.
public export
0 r249R189NoSourceInsert :
  (((offset, actor : Nat) -> (parent : Parent Nat) -> (component : Component R45Key R45Value Unit String) ->
     rawClosingActionAt Nat R45Key Unit String R45Value (S (S offset)) (restoredIndependentTrace False) = Just (OInsert actor parent component) -> Void),
   ((ordinal, actor, parent : Nat) -> (component : Component R45Key R45Value Unit String) ->
     rawClosingActionAt Nat R45Key Unit String R45Value ordinal (restoredIndependentTrace False) = Just (OInsert actor (ChildOf parent) component) -> Void))
r249R189NoSourceInsert = (late, child)
  where
    0 late : (offset, actor : Nat) -> (parent : Parent Nat) -> (component : Component R45Key R45Value Unit String) ->
      rawClosingActionAt Nat R45Key Unit String R45Value (S (S offset)) (restoredIndependentTrace False) = Just (OInsert actor parent component) -> Void
    late Z actor parent component read = case read of Refl impossible
    late (S Z) actor parent component read = case read of Refl impossible
    late (S (S Z)) actor parent component read = case read of Refl impossible
    late (S (S (S Z))) actor parent component read = case read of Refl impossible
    late (S (S (S (S farther)))) actor parent component read = case read of Refl impossible

    0 child : (ordinal, actor, parent : Nat) -> (component : Component R45Key R45Value Unit String) ->
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal (restoredIndependentTrace False) = Just (OInsert actor (ChildOf parent) component) -> Void
    child Z actor parent component read = case read of Refl impossible
    child (S Z) actor parent component read = case read of Refl impossible
    child (S (S offset)) actor parent component read = late offset actor (ChildOf parent) component read
