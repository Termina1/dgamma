module DGamma.L2R108ChosenOp

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenAction

%default total
%unbound_implicits off

||| Executable label readback from a recognized cell (uses its actual payload).
public export
chosenOp : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {owner, child : name} -> {0 slot : PacketSlot} -> {0 op : Action name key value world error} ->
  ChosenAction owner child slot op -> Action name key value world error
chosenOp {owner} {child} (ChosenBirth {comp}) = OInsert child (ChildOf owner) comp
chosenOp {owner} ChosenBegin = LBegin owner
chosenOp {owner} ChosenFinish = LAdvance owner
chosenOp {child} ChosenRetire = ORetire child
chosenOp {child} ChosenRemove = ORemove child
