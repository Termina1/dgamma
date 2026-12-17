module DGamma.L2R108ChosenOpExact

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenAction
import DGamma.L2R108ChosenOp

%default total
%unbound_implicits off

export
0 chosenOpExact : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {owner, child : name} -> {0 slot : PacketSlot} -> {0 op : Action name key value world error} ->
  (form : ChosenAction owner child slot op) -> op = chosenOp form
chosenOpExact (ChosenBirth {comp}) = Refl
chosenOpExact ChosenBegin = Refl
chosenOpExact ChosenFinish = Refl
chosenOpExact ChosenRetire = Refl
chosenOpExact ChosenRemove = Refl
