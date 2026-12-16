module DGamma.CP5L3R65ComplementBound

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import Data.List
import Data.Nat

%default total
%unbound_implicits off

public export
0 l3r65ComplementBound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {word, selected, rest : List (L3R61Forward whole)} ->
  L3R61Partition actor word selected rest -> LTE (length rest) (length word)
l3r65ComplementBound L3R61PartitionNil = LTEZero
l3r65ComplementBound (L3R61PartitionOwn _ tail) = lteSuccRight (l3r65ComplementBound tail)
l3r65ComplementBound (L3R61PartitionOther _ tail) = LTESucc (l3r65ComplementBound tail)
