module DGamma.L2R108ChosenSpineRefusal

import Data.List
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenCell
import DGamma.L2R108ChosenCellRefusal

%default total
%unbound_implicits off

||| The physical prefix before the first refusal consists only of passed cells.
public export
data ChosenSpineRefusal : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (owner, child : name) -> List PacketSlot -> {0 a, z : SystemState name key value world error} -> Transitions a z -> Type where
  TooShort : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    {0 a : SystemState name key value world error} -> (slot : PacketSlot) -> {0 slots : List PacketSlot} ->
    ChosenSpineRefusal owner child (slot :: slots) (NoTransitions {state = a})
  TooLong : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    {0 a, b, z : SystemState name key value world error} ->
    (edge : Transition a b) -> {0 rest : Transitions b z} -> ChosenSpineRefusal owner child [] (MoreTransitions edge rest)
  AtFirst : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    {0 a, b, z : SystemState name key value world error} -> {0 rest : Transitions b z} ->
    (slot : PacketSlot) -> {0 slots : List PacketSlot} -> (edge : Transition a b) -> ChosenCellRefusal owner child slot edge ->
    ChosenSpineRefusal owner child (slot :: slots) (MoreTransitions edge rest)
  AfterPassed : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    {0 a, b, z : SystemState name key value world error} -> {0 rest : Transitions b z} ->
    {0 slot : PacketSlot} -> {0 slots : List PacketSlot} -> {0 edge : Transition a b} ->
    (0 passed : ChosenCell owner child slot edge) -> ChosenSpineRefusal owner child slots rest ->
    ChosenSpineRefusal owner child (slot :: slots) (MoreTransitions edge rest)
