module DGamma.R264CoreCut

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Native split of just the owner's core. The post-cut core remains
||| separately typed and retains its own grammar; the bundle is not in it.
public export
record R264CoreCut
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (owner : name)
  {first, boundary : SystemState name key value world error}
  (core : Transitions first boundary) (width : Nat) where
  constructor MkR264CoreCut
  innerState : SystemState name key value world error
  coreConsumed : Transitions first innerState
  coreResidue : Transitions innerState boundary
  0 coreConsumedWidth : transitionCount coreConsumed = width
  0 coreCutExact : appendTransitions coreConsumed coreResidue = core
  0 coreResidueGrammar : ActorLifecycleCore nameEq owner coreResidue
