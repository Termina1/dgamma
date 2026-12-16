module DGamma.CP5L3R62SnocOwn

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import Data.List

%default total
%unbound_implicits off

||| Only the owner's selected word grows, at its literal right end.
public export
l3r62SnocOwn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {actor : name} -> {letters, selected, complement : List (L3R61Forward whole)} ->
  L3R61Partition actor letters selected complement -> (letter : L3R61Forward whole) ->
  (0 own : forwardActor letter = actor) ->
  L3R61Partition actor (letters ++ [letter]) (selected ++ [letter]) complement
l3r62SnocOwn L3R61PartitionNil _ own = L3R61PartitionOwn own L3R61PartitionNil
l3r62SnocOwn (L3R61PartitionOwn owns rest) letter own =
  L3R61PartitionOwn owns (l3r62SnocOwn rest letter own)
l3r62SnocOwn (L3R61PartitionOther apart rest) letter own =
  L3R61PartitionOther apart (l3r62SnocOwn rest letter own)
