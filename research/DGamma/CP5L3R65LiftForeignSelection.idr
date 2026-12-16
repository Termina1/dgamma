module DGamma.CP5L3R65LiftForeignSelection

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionUnique
import DGamma.CP5L3R62EraseForeign
import DGamma.CP5L3R62PartitionWord
import Decidable.Equality

%default total
%unbound_implicits off

||| R62/R64 foreign-selection transport, read backwards on literal
||| partitions: the computed pre-peel selection is certified unchanged.
public export
0 l3r65LiftForeignSelection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (nameEq : DecEq name) -> {picked : name} -> (watcher : name) -> (0 apart : Not (picked = watcher)) ->
  {before, peeled, after, chosen, others : List (L3R61Forward whole)} ->
  L3R61Partition picked before peeled after -> L3R61Partition watcher after chosen others ->
  (priorOthers : List (L3R61Forward whole) ** L3R61Partition watcher before chosen priorOthers)
l3r65LiftForeignSelection nameEq watcher apart {before} {chosen} peel remains =
  case l3r62PartitionWord nameEq watcher before of
    (priorChoice ** priorOthers ** prior) => case l3r62EraseForeign apart peel prior of
      (_ ** carried) => case l3r61PartitionUnique carried remains of
        (same, _) => (priorOthers ** replace {p = \word => L3R61Partition watcher before word priorOthers} same prior)
