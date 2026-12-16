module DGamma.CP5L3R65HeadPeelBound

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R65ComplementBound
import Data.List
import Data.Nat

%default total
%unbound_implicits off

||| Selecting the head's own actor removes at least that literal head.
public export
0 l3r65HeadPeelBound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {head : L3R61Forward whole} -> {tail, selected, rest : List (L3R61Forward whole)} ->
  L3R61Partition (forwardActor head) (head :: tail) selected rest -> LTE (length rest) (length tail)
l3r65HeadPeelBound (L3R61PartitionOwn _ part) = l3r65ComplementBound part
l3r65HeadPeelBound (L3R61PartitionOther apart _) = void (apart Refl)
