module DGamma.L2R69OwnerRolesAppend

import DGamma.Calculus
import DGamma.L2R23ChainWord
import DGamma.L2R69OwnerActionRole
import Data.List

%default total
%unbound_implicits off

||| Compose role observations in actual native append order.
export
0 ownerRolesAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, final : SystemState name key value world error} ->
  (prior : Transitions first middle) -> (tail : Transitions middle final) ->
  map ownerActionRole (chainWord (appendTransitions prior tail)) =
    map ownerActionRole (chainWord prior) ++ map ownerActionRole (chainWord tail)
ownerRolesAppend prior tail = trans (cong (map ownerActionRole) (chainWordAppend prior tail))
  (mapAppend ownerActionRole (chainWord prior) (chainWord tail))
