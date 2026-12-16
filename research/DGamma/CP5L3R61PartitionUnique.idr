module DGamma.CP5L3R61PartitionUnique

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition

%default total
%unbound_implicits off

||| Membership decisions may use any lawful DecEq; the literal ordered
||| partition agrees with every certified read of the same original word.
public export
0 l3r61PartitionUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {original, selectedL, complementL, selectedR, complementR : List (L3R61Forward whole)} ->
  L3R61Partition actor original selectedL complementL -> L3R61Partition actor original selectedR complementR ->
  (selectedL = selectedR, complementL = complementR)
l3r61PartitionUnique L3R61PartitionNil L3R61PartitionNil = (Refl, Refl)
l3r61PartitionUnique (L3R61PartitionOwn _ tailL) (L3R61PartitionOwn _ tailR) =
  case l3r61PartitionUnique tailL tailR of
    (Refl, Refl) => (Refl, Refl)
l3r61PartitionUnique (L3R61PartitionOther _ tailL) (L3R61PartitionOther _ tailR) =
  case l3r61PartitionUnique tailL tailR of
    (Refl, Refl) => (Refl, Refl)
l3r61PartitionUnique (L3R61PartitionOwn own tailL) (L3R61PartitionOther apart tailR) = void (apart own)
l3r61PartitionUnique (L3R61PartitionOther apart tailL) (L3R61PartitionOwn own tailR) = void (apart own)
