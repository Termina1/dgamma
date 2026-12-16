module DGamma.L2R108NativeDecisions

import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| Read the exact pair carried by any Fired edge, polymorphically.
public export
nativeDecisions : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b : SystemState name key value world error} -> Transition a b -> (DecEq name, DecEq key)
nativeDecisions (Fired ne ke _ _ _) = (ne, ke)
