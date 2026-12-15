module DGamma.R253RootFourRow

import DGamma.Calculus
import DGamma.R45BareDiamondDisciplineCounterexamplePositive

%default total
%unbound_implicits off

||| Until its own lifecycle, the selected row is absent or exactly the
||| fresh root cell. This is stronger than an inactive bit observation.
public export
0 R253RootFourRow : SystemState Nat R45Key R45Value Unit String -> Type
R253RootFourRow state = Either (lookupFiber @{r45NameEq} 4 (registry state) = Nothing)
  (lookupFiber @{r45NameEq} 4 (registry state) = Just (freshFiber r45Child Root))
