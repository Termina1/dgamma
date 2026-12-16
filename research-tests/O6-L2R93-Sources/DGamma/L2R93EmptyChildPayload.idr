module DGamma.L2R93EmptyChildPayload

import Data.List
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| No equality between components or their effect callbacks is required.
public export
record EmptyChildPayload (child : Component Bool (\_ => Unit) Unit String) where
  constructor MkEmptyChildPayload
  0 noChildDependencies : dependencies (componentDependencies child) = []
  0 noChildDeclarations : dependencies (componentProvisions child) = []
  0 noChildProgram : componentProgram child = []
