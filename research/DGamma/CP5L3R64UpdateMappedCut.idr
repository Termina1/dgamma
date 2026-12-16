module DGamma.CP5L3R64UpdateMappedCut

import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the shared actor's exact result to all-name projected cut
||| agreement. On each other name use both genuine projected run frames
||| and injectivity of the already supplied raw-name bijection.
public export
0 l3r64UpdateMappedCut :
  {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (raw : NameBijection name) -> (actor : name) ->
  {inL, inR, outL, outR : EffectState name key value world} ->
  L3R64MappedProjectedCut raw inL inR ->
  effectAmbient outL = effectAmbient outR ->
  bindings (effectTables outL actor) = bindings (effectTables outR (renameForward raw actor)) ->
  ((watcher : name) -> (0 apart : Not (watcher = actor)) ->
    bindings (effectTables outL watcher) = bindings (effectTables inL watcher)) ->
  ((watcher : name) -> (0 apart : Not (watcher = renameForward raw actor)) ->
    bindings (effectTables outR watcher) = bindings (effectTables inR watcher)) ->
  L3R64MappedProjectedCut raw outL outR
l3r64UpdateMappedCut {name} nameEq raw actor {outL} {outR} prior ambient owner frameL frameR =
  MkL3R64MappedProjectedCut ambient pointwise
  where
    0 pointwise : (watcher : name) ->
      bindings (effectTables outL watcher) = bindings (effectTables outR (renameForward raw watcher))
    pointwise watcher = case decEq @{nameEq} watcher actor of
      Yes same => replace {p = \at => bindings (effectTables outL at) = bindings (effectTables outR (renameForward raw at))} (sym same) owner
      No apart => trans (frameL watcher apart) (trans (cutRows prior watcher)
        (sym (frameR (renameForward raw watcher) (\mapped => apart
          (trans (sym (renameLeftInverse raw watcher)) (trans (cong (renameBackward raw) mapped) (renameLeftInverse raw actor)))))))
