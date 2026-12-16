module DGamma.L2R62SingletonOwnerProvides

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| One actual read discharges all declared provisions only when the
||| reached component's provision list is precisely that singleton.
export
0 singletonOwnerProvides : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (k : key) -> (installedValue : value k) -> (row : Fiber name key value world error) ->
  (0 declaration : dependencies (componentProvisions (fiberComponent row)) = [k]) ->
  (0 installed : lookupBinding {key} {value} @{ke} k (ownedValues (fiberTable row)) = Just installedValue) ->
  ActiveFiberProvidesAll ke row
singletonOwnerProvides ke k installedValue row declaration installed item present =
  each item (replace {p = Elem item} declaration present)
  where
    0 each : (requested : key) -> Elem requested [k] ->
      isJust (lookupBinding @{ke} requested (ownedValues (fiberTable row))) = True
    each _ Here = cong isJust installed
    each _ (There later) = absurd later
