module DGamma.L2R108ChosenSpine

import Data.List
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenCell

%default total
%unbound_implicits off

||| Internal reader spine. Runtime states are read from matching availability.
public export
data ChosenSpine : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (owner, child : name) -> List PacketSlot -> {0 a, z : SystemState name key value world error} -> Transitions a z -> Type where
  ChosenEnd : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    (state : SystemState name key value world error) -> ChosenSpine owner child [] (NoTransitions {state})
  ChosenNext : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    {0 slot : PacketSlot} -> {0 slots : List PacketSlot} -> {0 b, z : SystemState name key value world error} ->
    {0 rest : Transitions b z} -> (source : SystemState name key value world error) ->
    (edge : Transition source b) -> ChosenCell owner child slot edge ->
    ChosenSpine owner child slots rest -> ChosenSpine owner child (slot :: slots) (MoreTransitions edge rest)
