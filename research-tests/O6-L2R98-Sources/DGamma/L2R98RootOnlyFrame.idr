module DGamma.L2R98RootOnlyFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings

%default total
%unbound_implicits off

||| Ordered observations after deleting the shared Child5 head. The
||| reached endpoint keeps the moved inactive Root before the same tail.
public export
record RootOnlyFrame (root : Nat) (moving : Component Bool (\_ => Unit) Unit String)
    (old, current : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkRootOnlyFrame
  0 rootOnlyTail : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))
  0 originalWithoutChild : runtimeSnapshot old = MkRuntimeSnapshot (worldState old) rootOnlyTail
  0 reachedWithRoot : runtimeSnapshot current = MkRuntimeSnapshot (worldState old)
    (Bind root (freshFiber moving Root) :: rootOnlyTail)
