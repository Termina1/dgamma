module DGamma.CP5L3R62EraseOwn

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition

%default total
%unbound_implicits off

||| The erased actor owns no literal letters in the residual word.
public export
l3r62EraseOwn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {letters, selected, complement : List (L3R61Forward whole)} ->
  L3R61Partition actor letters selected complement -> L3R61Partition actor complement [] complement
l3r62EraseOwn L3R61PartitionNil = L3R61PartitionNil
l3r62EraseOwn (L3R61PartitionOwn _ tail) = l3r62EraseOwn tail
l3r62EraseOwn (L3R61PartitionOther apart tail) = L3R61PartitionOther apart (l3r62EraseOwn tail)
