module DGamma.CP5L3R62EraseForeign

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition

%default total
%unbound_implicits off

||| Delete the closing actor's selected subword. Every other actor keeps
||| the exact same selected index, including occurrences and stamps.
public export
l3r62EraseForeign :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {closing, watching : name} -> {letters, closed, retained, selected, others : List (L3R61Forward whole)} ->
  (0 apart : Not (closing = watching)) ->
  L3R61Partition closing letters closed retained -> L3R61Partition watching letters selected others ->
  (newOthers : List (L3R61Forward whole) ** L3R61Partition watching retained selected newOthers)
l3r62EraseForeign _ L3R61PartitionNil L3R61PartitionNil = ([] ** L3R61PartitionNil)
l3r62EraseForeign apart (L3R61PartitionOwn close rest) (L3R61PartitionOwn watch tail) =
  void (apart (trans (sym close) watch))
l3r62EraseForeign apart (L3R61PartitionOwn _ rest) (L3R61PartitionOther _ tail) =
  l3r62EraseForeign apart rest tail
l3r62EraseForeign apart (L3R61PartitionOther _ rest) (L3R61PartitionOwn watch tail) =
  case l3r62EraseForeign apart rest tail of
    (newOthers ** readback) => (newOthers ** L3R61PartitionOwn watch readback)
l3r62EraseForeign apart (L3R61PartitionOther _ rest) (L3R61PartitionOther {head} other tail) =
  case l3r62EraseForeign apart rest tail of
    (newOthers ** readback) => (head :: newOthers ** L3R61PartitionOther other readback)
