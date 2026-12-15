module DGamma.L2R63ReadReplacementShape

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes

%default total
%unbound_implicits off

||| Read back the acting row from an actual reached snapshot. It suffices
||| that the ordered replacement frame had that row present; the reached
||| registry may carry different uniqueness evidence.
export
0 readReplacementShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {source : SystemState name key value world error} ->
  {action : Action name key value world error} -> {tag : RuleTag} -> {ambient : world} ->
  (actor : name) -> (cells : Registry name key value world error) -> (old, next : Fiber name key value world error) ->
  (0 occupied : lookupFiber @{ne} actor cells = Just old) ->
  (checked : NativeActionShape name key world error value ne ke action source tag
    (MkRuntimeSnapshot ambient (replaceEntries @{ne} actor next (bindings cells)))) ->
  lookupFiber @{ne} actor (registry (shapeTarget checked)) = Just next
readReplacementShape {name} {key} {world} {error} {value} {ne} actor cells old next occupied checked =
  trans (byEntries (registry (shapeTarget checked)))
    (trans (cong (lookupEntries @{ne} actor) (cong snapshotBindings (shapeSnapshot checked)))
      (lookupReplaceEntries @{ne} actor old next (bindings cells) (trans (sym (byEntries cells)) occupied)))
  where
    0 byEntries : (table : Registry name key value world error) ->
      lookupFiber @{ne} actor table = lookupEntries @{ne} actor (bindings table)
    byEntries (MkCoeffectContext entries _) = Refl
