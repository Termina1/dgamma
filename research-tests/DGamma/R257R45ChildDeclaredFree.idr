module DGamma.R257R45ChildDeclaredFree

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R45BareDiamondDisciplineCounterexamplePositive

%default total
%unbound_implicits off

||| Root4's real keyless component is declaration-free in any registry.
public export
0 r257R45ChildDeclaredFree : (state : SystemState Nat R45Key R45Value Unit String) ->
  rootDeclaredProvisionsFree Nat R45Key Unit String R45Value r45KeyEq r45Child state = True
r257R45ChildDeclaredFree state = visit (registryFibers (registry state))
  where
    0 visit : (rows : List (Binding Nat (FiberAt Nat R45Key R45Value Unit String))) ->
      provisionsDisjointFrom {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String}
        @{r45KeyEq} r45Spec rows = True
    visit [] = Refl
    visit (Bind name row :: rest) = visit rest
