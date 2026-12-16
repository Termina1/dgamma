module DGamma.CP5L3R60Partition

import DGamma.Calculus
import DGamma.CP5L3R60Forward

%default total
%unbound_implicits off

||| Stable partition of the very same labels, not just of their actors or
||| generated functions. There is no constructor to drop, replace or copy one.
public export
data L3R60Partition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  name -> List (L3R60Forward whole) -> List (L3R60Forward whole) -> List (L3R60Forward whole) -> Type where
  L3R60PartitionNil :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {actor : name} -> L3R60Partition {whole} actor [] [] []
  L3R60PartitionOwn :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {actor : name} -> {head : L3R60Forward whole} -> {original, selected, complement : List (L3R60Forward whole)} ->
    (0 own : forwardActor head = actor) -> L3R60Partition actor original selected complement ->
    L3R60Partition actor (head :: original) (head :: selected) complement
  L3R60PartitionOther :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {actor : name} -> {head : L3R60Forward whole} -> {original, selected, complement : List (L3R60Forward whole)} ->
    (0 apart : Not (forwardActor head = actor)) -> L3R60Partition actor original selected complement ->
    L3R60Partition actor (head :: original) selected (head :: complement)
