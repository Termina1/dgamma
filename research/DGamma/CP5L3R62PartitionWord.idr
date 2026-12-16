module DGamma.CP5L3R62PartitionWord

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import Decidable.Equality

%default total
%unbound_implicits off

||| Partition the retained word without evaluating or recreating a letter.
public export
l3r62PartitionWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (nameEq : DecEq name) -> (actor : name) -> (letters : List (L3R61Forward whole)) ->
  (selected : List (L3R61Forward whole) ** complement : List (L3R61Forward whole) **
    L3R61Partition actor letters selected complement)
l3r62PartitionWord _ _ [] = ([] ** [] ** L3R61PartitionNil)
l3r62PartitionWord nameEq actor (head :: rest) =
  case l3r62PartitionWord nameEq actor rest of
    (selected ** complement ** partitioned) =>
      case decEq @{nameEq} (forwardActor head) actor of
        Yes own => (head :: selected ** complement ** L3R61PartitionOwn own partitioned)
        No apart => (selected ** head :: complement ** L3R61PartitionOther apart partitioned)
