module DGamma.L2R108ChosenPayload

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenAction
import DGamma.L2R108EmptyPayload

%default total
%unbound_implicits off

||| Only the birth slot reads the empty payload.
public export
ChosenPayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 owner, child : name} -> {0 slot : PacketSlot} -> {0 op : Action name key value world error} ->
  ChosenAction owner child slot op -> Type
ChosenPayload (ChosenBirth {comp}) = EmptyPayload comp
ChosenPayload ChosenBegin = Unit
ChosenPayload ChosenFinish = Unit
ChosenPayload ChosenRetire = Unit
ChosenPayload ChosenRemove = Unit
