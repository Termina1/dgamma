module DGamma.CP5L3R62Inventory

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R62ActorAt
import Decidable.Equality

%default total
%unbound_implicits off

||| All raw actors query one retained word, with a literal stable partition
||| and a physical current-episode certificate for each selection. Keeping
||| the prefix plan here lets individual edge producers extend both views.
public export
record L3R62Inventory
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  {first, cut, last : SystemState name key value world error} (whole : Transitions first last)
  (physical : Transitions first cut) (letters : List (L3R61Forward whole)) where
  constructor MkL3R62Inventory
  0 prefixPlan : L3R61PrefixPlan nameEq keyEq whole physical letters
  0 actorInventory : (actor : name) ->
    (selected : List (L3R61Forward whole) ** complement : List (L3R61Forward whole) **
      (L3R61Partition actor letters selected complement,
       L3R62ActorAt nameEq keyEq actor whole physical selected))
