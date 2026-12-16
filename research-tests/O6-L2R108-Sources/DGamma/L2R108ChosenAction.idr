module DGamma.L2R108ChosenAction

import DGamma.Calculus
import DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

||| Action forms for one caller-chosen pair, checked against the real edge.
public export
data ChosenAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (owner, child : name) -> PacketSlot -> Action name key value world error -> Type where
  ChosenBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 owner, child : name} -> {comp : Component key value world error} ->
    ChosenAction owner child ChildBirth (OInsert child (ChildOf owner) comp)
  ChosenBegin : {name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    ChosenAction {key} {world} {error} {value} owner child OwnerBegin (LBegin owner)
  ChosenFinish : {name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    ChosenAction {key} {world} {error} {value} owner child OwnerFinish (LAdvance owner)
  ChosenRetire : {name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    ChosenAction {key} {world} {error} {value} owner child ChildRetire (ORetire child)
  ChosenRemove : {name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    ChosenAction {key} {world} {error} {value} owner child ChildRemove (ORemove child)
