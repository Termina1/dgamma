module DGamma.CP5L3R17RetireInactiveBits

import DGamma.Calculus
import Data.Maybe

%default total
%unbound_implicits off

||| The additional observed control facts not supplied by a resident frame.
||| This projection does not inspect component, parent, or the owned table.
public export
l3r17RetireInactiveBits :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Fiber name key value world error) -> Maybe (Bool, Bool)
l3r17RetireInactiveBits = map (\fiber => (retired fiber, isInactive (fiberLifecycle fiber)))
