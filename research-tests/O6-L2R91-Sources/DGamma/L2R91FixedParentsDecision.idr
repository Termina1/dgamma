module DGamma.L2R91FixedParentsDecision

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91FixedRegistryLookupDecision

%default total
%unbound_implicits off

||| Every parent-presence conjunct inspects the same fixed target rows.
export
0 fixedParentsDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (left, right : DecEq name) -> (rows : List (Binding name (FiberAt name key value world error))) ->
  (cells : Registry name key value world error) ->
  parentsInvariant @{left} {name} {key} {world} {error} {value} rows cells =
  parentsInvariant @{right} {name} {key} {world} {error} {value} rows cells
fixedParentsDecision left right [] cells = Refl
fixedParentsDecision {name} {key} {world} {error} {value} left right (Bind _ row :: rest) cells =
  cong2 (\a, b => a && b) (sameParent (fiberParent row)) (fixedParentsDecision left right rest cells)
  where
    0 sameParent : (parent : Parent name) ->
      parentInvariant @{left} {name} {key} {world} {error} {value} parent cells =
      parentInvariant @{right} {name} {key} {world} {error} {value} parent cells
    sameParent Root = Refl
    sameParent (ChildOf parent) = cong isJust (fixedRegistryLookupDecision left right parent cells)
