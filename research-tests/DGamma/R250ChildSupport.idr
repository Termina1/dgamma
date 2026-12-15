module DGamma.R250ChildSupport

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

||| Child 3 is installed, unretired and supported at the shared cut and
||| the genuine source endpoint. Support is the CP3 least fixed point.
public export
0 r250ChildSupport :
  (lookupFiber @{r45NameEq} 3 (registry (r250Cut 8)) =
      Just (setFiberLifecycle r45ChildFresh (Active id EmptyView)),
   isSupported @{r45NameEq} @{r45KeyEq} 3 (r250Cut 8) = True,
   isSupported @{r45NameEq} @{r45KeyEq} 3 (r250Cut 12) = True)
r250ChildSupport = (Refl, Refl, Refl)
