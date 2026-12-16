module DGamma.CP5L3R62InitialInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r62InitialInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> (whole : Transitions first last) ->
  (0 empty : bindings (registry first) = []) -> L3R62Inventory nameEq keyEq whole NoTransitions []
l3r62InitialInventory nameEq keyEq {first} whole empty =
  MkL3R62Inventory (L3R61PrefixStart nameEq keyEq whole)
    (\actor => ([] ** [] ** (L3R61PartitionNil,
      L3R62Off nameEq keyEq actor whole NoTransitions (emptyRegistryUninstalled nameEq actor first empty))))
