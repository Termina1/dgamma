module DGamma.L2R35LeafWrites

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R35EmptyLeafRules
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Model of expected writes, not an observed successful checked transition.
public export
emptyLeafWrites : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> name -> Parent name -> CoeffectSpec key ->
  SystemState name key value world error -> RuntimeSnapshot name key world error value
emptyLeafWrites {name} {key} {world} {error} {value} ne actor parent provisions before =
  MkRuntimeSnapshot (worldState before) (replaceEntries @{ne} actor active
    (replaceEntries @{ne} actor reloading (registryFibers (registry before))))
  where
    base : Fiber name key value world error
    base = freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent
    active : Fiber name key value world error
    active = setFiberLifecycle base (Active id EmptyView)
    reloading : Fiber name key value world error
    reloading = setFiberLifecycle base (Reloading [] id EmptyView)
