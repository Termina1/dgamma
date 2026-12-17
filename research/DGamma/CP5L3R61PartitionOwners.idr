module DGamma.CP5L3R61PartitionOwners

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import Data.List.Quantifiers

%default total
%unbound_implicits off

public export
0 l3r61PartitionOwners :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {original, selected, complement : List (L3R61Forward whole)} ->
  L3R61Partition actor original selected complement ->
  (All (\label => forwardActor label = actor) selected,
   All (\label => Not (forwardActor label = actor)) complement)
l3r61PartitionOwners L3R61PartitionNil = ([], [])
l3r61PartitionOwners (L3R61PartitionOwn own tail) =
  case l3r61PartitionOwners tail of
    (ownProof, otherProof) => (own :: ownProof, otherProof)
l3r61PartitionOwners (L3R61PartitionOther apart tail) =
  case l3r61PartitionOwners tail of
    (ownProof, otherProof) => (ownProof, apart :: otherProof)
