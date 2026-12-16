module DGamma.CP5L3R65ComplementMember

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import Data.List.Elem

%default total
%unbound_implicits off

||| A stable complement keeps original labels, not merely their owners.
public export
0 l3r65ComplementMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {original, selected, residual : List (L3R61Forward whole)} ->
  {letter : L3R61Forward whole} ->
  L3R61Partition actor original selected residual -> Elem letter residual -> Elem letter original
l3r65ComplementMember L3R61PartitionNil member = case member of
  Here impossible
  There _ impossible
l3r65ComplementMember (L3R61PartitionOwn _ tail) member = There (l3r65ComplementMember tail member)
l3r65ComplementMember (L3R61PartitionOther _ tail) Here = Here
l3r65ComplementMember (L3R61PartitionOther _ tail) (There member) = There (l3r65ComplementMember tail member)
