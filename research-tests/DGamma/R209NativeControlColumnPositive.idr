module DGamma.R209NativeControlColumnPositive

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4SupportSolution
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlColumnSpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.R39RelationalMapAlgebraPositive
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root0 has actually generated and retired child1 in the R45 prefix.
||| Finish0 and insert/start/finish independent actor2, then remove child1.
||| These states are literal native registry operations, not fallback runs.
public export
r209ColumnState : Nat -> SystemState Nat R45Key R45Value Unit String
r209ColumnState Z = r45SourceFinal
r209ColumnState (S Z) = MkSystemState ()
  (replaceBinding @{r45NameEq} 0 (MkFiber r45Parent Root False emptyOwned (Active id EmptyView)) r45SourceFinalRegistry)
r209ColumnState (S (S Z)) = MkSystemState ()
  (insertBinding @{r45NameEq} 2 (freshFiber r45Child Root)
    (replaceBinding @{r45NameEq} 0 (MkFiber r45Parent Root False emptyOwned (Active id EmptyView)) r45SourceFinalRegistry) Refl)
r209ColumnState (S (S (S Z))) = MkSystemState ()
  (replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))
    (insertBinding @{r45NameEq} 2 (freshFiber r45Child Root)
    (replaceBinding @{r45NameEq} 0 (MkFiber r45Parent Root False emptyOwned (Active id EmptyView)) r45SourceFinalRegistry) Refl))
r209ColumnState (S (S (S (S Z)))) = MkSystemState ()
  (replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))
    (replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))
    (insertBinding @{r45NameEq} 2 (freshFiber r45Child Root)
    (replaceBinding @{r45NameEq} 0 (MkFiber r45Parent Root False emptyOwned (Active id EmptyView)) r45SourceFinalRegistry) Refl)))
r209ColumnState (S (S (S (S (S _))))) = MkSystemState ()
  (deleteBinding @{r45NameEq} 1
    (replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))
    (replaceBinding @{r45NameEq} 2 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))
    (insertBinding @{r45NameEq} 2 (freshFiber r45Child Root)
    (replaceBinding @{r45NameEq} 0 (MkFiber r45Parent Root False emptyOwned (Active id EmptyView)) r45SourceFinalRegistry) Refl))))

||| Both exact native activation edges at the child-release cut.
public export
0 r209ColumnSpine : Transitions (r209ColumnState 2) (r209ColumnState 4)
r209ColumnSpine = MoreTransitions (Fired {before = r209ColumnState 2} {afterState = r209ColumnState 3} r45NameEq r45KeyEq (LBegin 2) LBeginTag Refl)
  (MoreTransitions (Fired {before = r209ColumnState 3} {afterState = r209ColumnState 4} r45NameEq r45KeyEq (LAdvance 2) LFinishTag Refl) NoTransitions)

||| Native child removal after both activations, from the exact reached fiber.
public export
0 r209ColumnRemove : Transition (r209ColumnState 4) (r209ColumnState 5)
r209ColumnRemove = Fired r45NameEq r45KeyEq (ORemove 1) ORemoveTag Refl
