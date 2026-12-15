module DGamma.L2R65RemoveReady

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4ProgressNoDeadlock

%default total
%unbound_implicits off

||| Native leaf removal for either parent kind, only from the actual
||| retired, inactive row with a checked negative child scan.
export
0 removeReady : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (cells : Registry name key value world error) -> (row : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{ne} actor cells = Just row) ->
  (0 marked : retired row = True) -> (0 inactive : isInactive (fiberLifecycle row) = True) ->
  (0 leaf : hasChild {name} {key} {value} {world} {error} @{ne} actor cells = False) ->
  (0 valid : registryWellFormed {name} {key} {value} {world} {error} @{ne} @{ke}
    (MkSystemState ambient cells) = True) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{ne} @{ke}
    (ORemove actor) (MkSystemState ambient cells) = Just
    (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} actor cells))
removeReady ne ke actor ambient cells row found marked inactive leaf valid =
  checkedFromRaw ne ke (ORemove actor) (MkSystemState ambient cells)
    (MkSystemState ambient (deleteBinding @{ne} actor cells)) ORemoveTag valid
    (rewrite found in rewrite marked in rewrite inactive in rewrite leaf in Refl)
