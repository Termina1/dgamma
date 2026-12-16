module DGamma.CP5L3R60PartitionUnique

import DGamma.Calculus
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60Partition

%default total
%unbound_implicits off

||| Membership decisions may use any lawful DecEq; the literal ordered
||| partition agrees with every certified read of the same original word.
public export
0 l3r60PartitionUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {original, selectedL, complementL, selectedR, complementR : List (L3R60Forward whole)} ->
  L3R60Partition actor original selectedL complementL -> L3R60Partition actor original selectedR complementR ->
  (selectedL = selectedR, complementL = complementR)
l3r60PartitionUnique L3R60PartitionNil L3R60PartitionNil = (Refl, Refl)
l3r60PartitionUnique (L3R60PartitionOwn _ tailL) (L3R60PartitionOwn _ tailR) =
  case l3r60PartitionUnique tailL tailR of
    (Refl, Refl) => (Refl, Refl)
l3r60PartitionUnique (L3R60PartitionOther _ tailL) (L3R60PartitionOther _ tailR) =
  case l3r60PartitionUnique tailL tailR of
    (Refl, Refl) => (Refl, Refl)
l3r60PartitionUnique (L3R60PartitionOwn own tailL) (L3R60PartitionOther apart tailR) = void (apart own)
l3r60PartitionUnique (L3R60PartitionOther apart tailL) (L3R60PartitionOwn own tailR) = void (apart own)
