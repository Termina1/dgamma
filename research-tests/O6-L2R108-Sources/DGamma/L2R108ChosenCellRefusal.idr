module DGamma.L2R108ChosenCellRefusal

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R108ChosenAction
import DGamma.L2R108ChosenPayload

%default total
%unbound_implicits off

||| The first failed test on this actual edge: label, then tag, then payload.
public export
data ChosenCellRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (owner, child : name) -> (slot : PacketSlot) ->
  {0 a, b : SystemState name key value world error} -> Transition a b -> Type where
  WrongAction : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    {0 slot : PacketSlot} -> {0 a, b : SystemState name key value world error} -> {0 edge : Transition a b} ->
    (0 wrong : Not (ChosenAction owner child slot (transitionAction edge))) -> ChosenCellRefusal owner child slot edge
  WrongTag : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    {0 slot : PacketSlot} -> {0 a, b : SystemState name key value world error} -> {0 edge : Transition a b} ->
    (0 form : ChosenAction owner child slot (transitionAction edge)) ->
    (0 wrong : Not (transitionTag edge = packetExpectedTag slot)) -> ChosenCellRefusal owner child slot edge
  WrongPayload : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    {0 slot : PacketSlot} -> {0 a, b : SystemState name key value world error} -> {0 edge : Transition a b} ->
    (0 form : ChosenAction owner child slot (transitionAction edge)) ->
    (0 tag : transitionTag edge = packetExpectedTag slot) ->
    (0 wrong : Not (ChosenPayload form)) -> ChosenCellRefusal owner child slot edge
