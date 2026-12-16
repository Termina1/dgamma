module DGamma.L2R108EmptyPayload

import Data.List
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| The actual inserted component: no callback or component comparison.
public export
record EmptyPayload {key, world, error : Type} {value : key -> Type}
    (comp : Component key value world error) where
  constructor MkEmptyPayload
  0 noDependencies : dependencies (componentDependencies comp) = []
  0 noDeclarations : dependencies (componentProvisions comp) = []
  0 noProgram : componentProgram comp = []
