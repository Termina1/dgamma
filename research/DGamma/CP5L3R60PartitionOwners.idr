module DGamma.CP5L3R60PartitionOwners

import DGamma.Calculus
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60Partition
import Data.List.Quantifiers

%default total
%unbound_implicits off

public export
0 l3r60PartitionOwners :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {original, selected, complement : List (L3R60Forward whole)} ->
  L3R60Partition actor original selected complement ->
  (All (\label => forwardActor label = actor) selected,
   All (\label => Not (forwardActor label = actor)) complement)
l3r60PartitionOwners L3R60PartitionNil = ([], [])
l3r60PartitionOwners (L3R60PartitionOwn own tail) =
  case l3r60PartitionOwners tail of
    (ownProof, otherProof) => (own :: ownProof, otherProof)
l3r60PartitionOwners (L3R60PartitionOther apart tail) =
  case l3r60PartitionOwners tail of
    (ownProof, otherProof) => (ownProof, apart :: otherProof)
