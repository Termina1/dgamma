module DGamma.L2R91FixedRegistryLookupDecision

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91FixedTableLookupDecision

%default total
%unbound_implicits off

||| The actual target registry has one set of bindings, regardless of
||| which lawful name comparison is used to inspect it.
export
0 fixedRegistryLookupDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (left, right : DecEq name) -> (wanted : name) -> (cells : Registry name key value world error) ->
  lookupFiber @{left} {name} {key} {world} {error} {value} wanted cells =
  lookupFiber @{right} {name} {key} {world} {error} {value} wanted cells
fixedRegistryLookupDecision left right wanted (MkCoeffectContext entries _) =
  fixedTableLookupDecision left right wanted entries
