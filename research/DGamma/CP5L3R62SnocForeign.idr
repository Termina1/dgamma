module DGamma.CP5L3R62SnocForeign

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import Data.List

%default total
%unbound_implicits off

||| Appending a foreign letter does not change this actor's selected list.
public export
l3r62SnocForeign :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {letters, selected, complement : List (L3R61Forward whole)} ->
  L3R61Partition actor letters selected complement -> (letter : L3R61Forward whole) ->
  (0 apart : Not (forwardActor letter = actor)) ->
  L3R61Partition actor (letters ++ [letter]) selected (complement ++ [letter])
l3r62SnocForeign L3R61PartitionNil _ apart = L3R61PartitionOther apart L3R61PartitionNil
l3r62SnocForeign (L3R61PartitionOwn own rest) letter apart =
  L3R61PartitionOwn own (l3r62SnocForeign rest letter apart)
l3r62SnocForeign (L3R61PartitionOther other rest) letter apart =
  L3R61PartitionOther other (l3r62SnocForeign rest letter apart)
