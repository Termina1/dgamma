module DGamma.L2R61DoubleReplaceSnapshot

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings

%default total
%unbound_implicits off

||| Exact host projection of both writes of a native lifecycle pair.
||| Preserve the binding order and leave both writes explicit.
export
0 doubleReplaceSnapshot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (opened, finished : Fiber name key value world error) ->
  (ambient : world) -> (cells : Registry name key value world error) ->
  runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient
    (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor finished (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor opened cells))) =
  MkRuntimeSnapshot ambient (replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} actor finished (replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} actor opened (bindings cells)))
doubleReplaceSnapshot ne actor opened finished ambient (MkCoeffectContext entries unique) = Refl
