module DGamma.L2R86ReplaceOverlay

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R14LocalOperations
import DGamma.L2R15OperationSnapshots
import DGamma.L2R86RootOverlay

%default total
%unbound_implicits off

||| Two writes of the same owned row and the same output world preserve
||| the exact ordered overlay, independently of all uniqueness certificates.
export
0 replaceOverlay : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (actor, root : Nat) -> (0 foreign : Not (actor = root)) ->
  (comp : Component key value world error) -> (row : Fiber Nat key value world error) ->
  (output : world) -> (before, current : SystemState Nat key value world error) ->
  (0 overlay : runtimeSnapshot current = rootOverlay root comp (runtimeSnapshot before)) ->
  runtimeSnapshot (MkSystemState output (replaceBinding @{ne} actor row (registry current))) =
  rootOverlay root comp (runtimeSnapshot (MkSystemState output (replaceBinding @{ne} actor row (registry before))))
replaceOverlay ne actor root foreign comp row output before current overlay =
  trans (nativeReplaceSnapshot ne actor row output (registry current))
    (trans (cong (MkRuntimeSnapshot output . replaceEntries @{ne} actor row) (cong snapshotBindings overlay))
      (trans (cong (MkRuntimeSnapshot output) (localReplaceFreshHead ne actor root row (freshFiber comp Root)
        (bindings (registry before)) foreign (decEq @{ne} actor root) Refl))
        (sym (cong (rootOverlay root comp) (nativeReplaceSnapshot ne actor row output (registry before))))))
