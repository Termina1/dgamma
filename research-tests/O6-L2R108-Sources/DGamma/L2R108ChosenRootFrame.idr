module DGamma.L2R108ChosenRootFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings

%default total
%unbound_implicits off

||| Ordered observations after deleting the shared the chosen child head. The
||| reached endpoint keeps the moved inactive Root before the same tail.
public export
record ChosenRootFrame {name, key, world, error : Type} {value : key -> Type}
    (root : name) (moving : Component key value world error)
    (old, current : SystemState name key value world error) where
  constructor MkChosenRootFrame
  0 rootOnlyTail : List (Binding name (FiberAt name key value world error))
  0 originalWithoutChild : runtimeSnapshot old = MkRuntimeSnapshot (worldState old) rootOnlyTail
  0 reachedWithRoot : runtimeSnapshot current = MkRuntimeSnapshot (worldState old)
    (Bind root (freshFiber moving Root) :: rootOnlyTail)
