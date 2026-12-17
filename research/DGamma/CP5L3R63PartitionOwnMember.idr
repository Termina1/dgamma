module DGamma.CP5L3R63PartitionOwnMember

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import Data.List.Elem

%default total
%unbound_implicits off

||| Follow a literal letter into the selected word of its own actor.
public export
0 l3r63PartitionOwnMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {word, selected, complement : List (L3R61Forward whole)} -> {letter : L3R61Forward whole} ->
  L3R61Partition actor word selected complement -> Elem letter word ->
  (0 owner : forwardActor letter = actor) -> Elem letter selected
l3r63PartitionOwnMember L3R61PartitionNil member _ = case member of
  Here impossible
  There _ impossible
l3r63PartitionOwnMember (L3R61PartitionOwn _ _) Here _ = Here
l3r63PartitionOwnMember (L3R61PartitionOwn _ tail) (There later) owner =
  There (l3r63PartitionOwnMember tail later owner)
l3r63PartitionOwnMember (L3R61PartitionOther apart _) Here owner = void (apart owner)
l3r63PartitionOwnMember (L3R61PartitionOther _ tail) (There later) owner = l3r63PartitionOwnMember tail later owner
