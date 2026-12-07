module DGamma.R210SelectedCoreControlFixture

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R210EmptyControlReplayPositive
import Data.List
import Data.List.Elem
import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| New native two-episode schedule, not the R45/R209 child fixture path.
||| Roots 4 and 5 are installed in full; child 6 is born, retired and removed
||| during root 5's OWN checked body, before the final pure yielding step.
public export
r210CoreState : Nat -> SystemState Nat R45Key R45Value Unit String
r210CoreState position = MkSystemState () (cut position)
  where
    root4 : Registry Nat R45Key R45Value Unit String
    root4 = insertBinding @{r45NameEq} 4 r45ChildFreshRoot emptyContext Refl
      where
        r45ChildFreshRoot : Fiber Nat R45Key R45Value Unit String
        r45ChildFreshRoot = freshFiber r45Child Root
    roots : Registry Nat R45Key R45Value Unit String
    roots = insertBinding @{r45NameEq} 5 r45ParentFresh root4 Refl
    opening4 : Registry Nat R45Key R45Value Unit String
    opening4 = replaceBinding @{r45NameEq} 4 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView)) roots
    finished4 : Registry Nat R45Key R45Value Unit String
    finished4 = replaceBinding @{r45NameEq} 4 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)) opening4
    opening5 : Registry Nat R45Key R45Value Unit String
    opening5 = replaceBinding @{r45NameEq} 5 r45ParentBegun finished4
    child6 : Registry Nat R45Key R45Value Unit String
    child6 = insertBinding @{r45NameEq} 6 (freshFiber r45Child (ChildOf 5)) opening5 Refl
    retired6 : Registry Nat R45Key R45Value Unit String
    retired6 = replaceBinding @{r45NameEq} 6 (retireFiber (freshFiber r45Child (ChildOf 5))) child6
    removed6 : Registry Nat R45Key R45Value Unit String
    removed6 = deleteBinding @{r45NameEq} 6 retired6
    cut : Nat -> Registry Nat R45Key R45Value Unit String
    cut 0 = emptyContext
    cut 1 = root4
    cut 2 = roots
    cut 3 = opening4
    cut 4 = finished4
    cut 5 = opening5
    cut 6 = child6
    cut 7 = retired6
    cut _ = removed6
