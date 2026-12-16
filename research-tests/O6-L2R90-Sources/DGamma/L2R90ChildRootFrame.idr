module DGamma.L2R90ChildRootFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings

%default total
%unbound_implicits off

||| The exact ordered frame while Child5 is resident. The moved inactive
||| Root sits *behind* the Child5 head, not ahead of it. The shared ordered
||| tail and world are observations; no registry proof objects are equated.
public export
record ChildRootFrame (root : Nat) (comp : Component Bool (\_ => Unit) Unit String)
  (child : Fiber Nat Bool (\_ => Unit) Unit String)
  (before, current : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkChildRootFrame
  0 childTail : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))
  0 oldChildHead : runtimeSnapshot before = MkRuntimeSnapshot (worldState before) (Bind 5 child :: childTail)
  0 reachedChildHead : runtimeSnapshot current = MkRuntimeSnapshot (worldState before)
    (Bind 5 child :: Bind root (freshFiber comp Root) :: childTail)
