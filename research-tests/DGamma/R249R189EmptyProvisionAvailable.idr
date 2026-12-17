module DGamma.R249R189EmptyProvisionAvailable

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The fixture's empty provision set is free at every runtime state.
public export
0 r249R189EmptyProvisionAvailable : (state : SystemState Nat R45Key R45Value Unit String) ->
  rootDeclaredProvisionsFree Nat R45Key Unit String R45Value r45KeyEq r45Child state = True
r249R189EmptyProvisionAvailable state = traverse (registryFibers {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String} (registry state))
  where
    0 traverse : (rows : List (Binding Nat (FiberAt Nat R45Key R45Value Unit String))) ->
      provisionsDisjointFrom {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String}
        @{r45KeyEq} (componentProvisions r45Child) rows = True
    traverse [] = Refl
    traverse (Bind actor row :: rest) = traverse rest
