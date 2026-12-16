module DGamma.L2R108CellLabel

import Data.DPair
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenAction
import DGamma.L2R108ChosenPayload
import DGamma.L2R108EmptyPayload

%default total
%unbound_implicits off

||| Eliminate the birth form to read its own component and its empty payload.
export
cellBirthLabel : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 owner, child : name} -> {0 op : Action name key value world error} ->
  (form : ChosenAction owner child ChildBirth op) -> (0 empty : ChosenPayload form) ->
  Subset (Component key value world error) (\comp => (op = OInsert child (ChildOf owner) comp, EmptyPayload comp))
cellBirthLabel (ChosenBirth {comp}) empty = Element comp (Refl, empty)
