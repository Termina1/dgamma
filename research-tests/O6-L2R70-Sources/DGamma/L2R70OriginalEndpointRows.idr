module DGamma.L2R70OriginalEndpointRows

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R34Protocol
import DGamma.L2R53Publisher
import DGamma.L2R65YieldingOwner
import DGamma.L2R66DeclarationRoster
import DGamma.L2R70LiveEndpointRow

%default total
%unbound_implicits off

||| Native terminal names and lookup-certified live rows for the original
||| branch. The support and dependency proofs must still be constructed.
public export
record OriginalEndpointRows (state : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkOriginalEndpointRows
  0 observedNames : declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (registry state)) = [(8,[True]), (6,[]), (5,[False]), (3,[]), (0,[])]
  rowZero : LiveEndpointRow state 0 Root (siblingProgram [0,1,2])
  rowThree : LiveEndpointRow state 3 (ChildOf 0) (siblingProgram [])
  rowFive : LiveEndpointRow state 5 Root (publishingRoot False)
  rowSix : LiveEndpointRow state 6 Root yieldingOwner
  rowEight : LiveEndpointRow state 8 Root (publishingRoot True)
