module DGamma.R272CoreFinish

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| One literal Finish of the selected owner, including its occurrence
||| path. Equal raw requests are not a choice of occurrence.
public export
record R272CoreFinish {name, key, world, error : Type} {value : key -> Type}
  {first, bound : SystemState name key value world error} (owner : name) (core : Transitions first bound) where
  constructor MkR272CoreFinish
  finishBefore : SystemState name key value world error
  finishAfter : SystemState name key value world error
  finishEdge : Transition finishBefore finishAfter
  0 finishOccurrence : OccursIn finishEdge core
  0 finishRequest : transitionAction finishEdge = LAdvance owner
  0 finishRule : transitionTag finishEdge = LFinishTag
