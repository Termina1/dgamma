module DGamma.L2R108ChosenCell

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R108ChosenAction
import DGamma.L2R108ChosenPayload

%default total
%unbound_implicits off

||| A recognized view of one original edge, not a rebuilt transition.
public export
record ChosenCell {name, key, world, error : Type} {value : key -> Type}
    (owner, child : name) (slot : PacketSlot)
    {0 before, after : SystemState name key value world error} (0 edge : Transition before after) where
  constructor MkChosenCell
  actionForm : ChosenAction owner child slot (transitionAction edge)
  0 tagMatch : transitionTag edge = packetExpectedTag slot
  0 emptyPayload : ChosenPayload actionForm
