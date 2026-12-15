module DGamma.L2R86OverlayLookup

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R86RootOverlay

%default total
%unbound_implicits off

||| Read a foreign installed row under the *observed* inactive Root head,
||| including when the current registry came from subsequent checked edits.
export
0 overlayLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor, root : name) -> (0 foreign : Not (actor = root)) ->
  (comp : Component key value world error) -> (before, current : SystemState name key value world error) ->
  (0 overlay : runtimeSnapshot current = rootOverlay root comp (runtimeSnapshot before)) ->
  lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry current) =
  lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry before)
overlayLookup {name} {key} {world} {error} {value} ne actor root foreign comp
    (MkSystemState _ (MkCoeffectContext base _)) (MkSystemState _ (MkCoeffectContext rows _)) overlay =
  trans (cong read (cong snapshotBindings overlay)) (observe (decEq @{ne} actor root) Refl)
  where
    0 read : List (Binding name (FiberAt name key value world error)) -> Maybe (Fiber name key value world error)
    read = lookupEntries @{ne} {value = FiberAt name key value world error} actor

    0 observe : (seen : Dec (actor = root)) -> (0 exact : decEq @{ne} actor root = seen) ->
      read (Bind root (freshFiber comp Root) :: base) = read base
    observe (Yes same) exact = absurd (foreign same)
    observe (No _) exact = rewrite exact in Refl
