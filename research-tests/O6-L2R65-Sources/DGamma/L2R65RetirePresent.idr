module DGamma.L2R65RetirePresent

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock

%default total
%unbound_implicits off

||| Native Retire at a known present row. The next registry is the actual
||| replacement; no child control or unrelated row is synthesized.
export
0 retirePresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (cells : Registry name key value world error) -> (row : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{ne} actor cells = Just row) ->
  (0 valid : registryWellFormed {name} {key} {value} {world} {error} @{ne} @{ke} (MkSystemState ambient cells) = True) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{ne} @{ke} (ORetire actor) (MkSystemState ambient cells) = Just
    (ORetireTag, MkSystemState ambient (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (retireFiber row) cells)),
   lookupFiber {name} {key} {value} {world} {error} @{ne} actor (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (retireFiber row) cells) = Just (retireFiber row))
retirePresent {name} {key} {value} {world} {error} ne ke actor ambient cells row found valid =
  (checkedFromRaw ne ke (ORetire actor) (MkSystemState ambient cells)
    (MkSystemState ambient (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (retireFiber row) cells)) ORetireTag valid
    (rewrite found in Refl),
   lookupReplacedFiber {name} {key} {value} {world} {error} @{ne} actor row (retireFiber row) cells found)
