module DGamma.CP5L3R61Partition

import DGamma.Calculus
import DGamma.CP5L3R61Forward

%default total
%unbound_implicits off

||| Stable partition of the very same labels, not just of their actors or
||| generated functions. There is no constructor to drop, replace or copy one.
public export
data L3R61Partition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  name -> List (L3R61Forward whole) -> List (L3R61Forward whole) -> List (L3R61Forward whole) -> Type where
  L3R61PartitionNil :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {actor : name} -> L3R61Partition {whole} actor [] [] []
  L3R61PartitionOwn :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {actor : name} -> {head : L3R61Forward whole} -> {original, selected, complement : List (L3R61Forward whole)} ->
    (0 own : forwardActor head = actor) -> L3R61Partition actor original selected complement ->
    L3R61Partition actor (head :: original) (head :: selected) complement
  L3R61PartitionOther :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {actor : name} -> {head : L3R61Forward whole} -> {original, selected, complement : List (L3R61Forward whole)} ->
    (0 apart : Not (forwardActor head = actor)) -> L3R61Partition actor original selected complement ->
    L3R61Partition actor (head :: original) selected (head :: complement)
