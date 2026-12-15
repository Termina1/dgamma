module DGamma.L2R86ProvisionBeforeWrite

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R86ReplaceKeepsProvisionScan

%default total
%unbound_implicits off

||| Carry a provision guard back across the ordered snapshot of a genuine
||| declaration-preserving replacement, even if the callback changed world.
export
0 provisionBeforeWrite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (provision : CoeffectSpec key) ->
  (old, new : Fiber name key value world error) -> (before, after : SystemState name key value world error) ->
  (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry before) = Just old) ->
  (0 sameDecl : componentProvisions (fiberComponent old) = componentProvisions (fiberComponent new)) ->
  (0 written : snapshotBindings (runtimeSnapshot after) = replaceEntries @{ne} actor new (bindings (registry before))) ->
  (0 allowed : provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision (bindings (registry after)) = True) ->
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision (bindings (registry before)) = True
provisionBeforeWrite {name} {key} {world} {error} {value} ne ke actor provision old new before after found sameDecl written allowed =
  trans (sym (replaceKeepsProvisionScan ne ke actor provision old new (bindings (registry before))
    (lookupFiberEntries ne actor old (registry before) found) sameDecl))
    (trans (sym (cong (provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision) written)) allowed)
