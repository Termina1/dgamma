module DGamma.L2R66SnapshotDecision

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R66DeclarationRoster

%default total
%unbound_implicits off

||| Only a selected Boolean decision is transported. The target binding
||| list, any certificate in its registry and its world are not identified.
export
0 snapshotDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (query : List (name, List key) -> Bool) -> (lit : List (name, List key)) ->
  (original, returned : RuntimeSnapshot name key world error value) ->
  (0 same : original = returned) ->
  (0 sourceRead : declarationRoster {name} {key} {world} {error} {value}
    (snapshotBindings original) = lit) ->
  query (declarationRoster {name} {key} {world} {error} {value} (snapshotBindings returned)) = query lit
snapshotDecision query lit original _ Refl sourceRead = cong query sourceRead
