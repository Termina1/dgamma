module DGamma.L2R108ChosenChildFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings

%default total
%unbound_implicits off

||| The exact ordered frame while chosen child is resident. The moved inactive
||| Root sits *behind* the chosen child head, not ahead of it. The shared ordered
||| tail and world are observations; no registry proof objects are equated.
public export
record ChosenChildFrame {name, key, world, error : Type} {value : key -> Type}
  (chosen, root : name) (comp : Component key value world error)
  (child : Fiber name key value world error)
  (before, current : SystemState name key value world error) where
  constructor MkChosenChildFrame
  0 childTail : List (Binding name (FiberAt name key value world error))
  0 oldChildHead : runtimeSnapshot before = MkRuntimeSnapshot (worldState before) (Bind chosen child :: childTail)
  0 reachedChildHead : runtimeSnapshot current = MkRuntimeSnapshot (worldState before)
    (Bind chosen child :: Bind root (freshFiber comp Root) :: childTail)
