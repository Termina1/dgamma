module DGamma.L2R80OwnerFromReplacementRows

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Read the exact replacement payload using the authenticated presence of
||| the old owner, without comparing registry uniqueness fields.
export
0 ownerFromReplacementRows : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (old, next : Fiber name key value world error) ->
  (before, after : Registry name key value world error) ->
  (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} actor before = Just old) ->
  (0 rows : bindings after = replaceEntries @{ne} actor next (bindings before)) ->
  lookupFiber @{ne} {name} {key} {world} {error} {value} actor after = Just next
ownerFromReplacementRows ne actor old next (MkCoeffectContext entries _) (MkCoeffectContext later _) found rows =
  trans (cong (lookupEntries @{ne} actor) rows) (lookupReplaceEntries @{ne} actor old next entries found)
