module DGamma.L2R92OriginalPacketNonRoot

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R92PacketNonRootSources
import DGamma.L2R92RetireNotRootAtSource
import DGamma.L2R92RemoveNotRootAtSource

%default total
%unbound_implicits off

||| The original ChildOf Insert, Begin and Advance classify by action;
||| the two controls classify by their actual original source rows.
export
0 originalPacketNonRoot : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) -> PacketNonRootSources states
originalPacketNonRoot states old = MkPacketNonRootSources Refl Refl Refl
  (childRetireNotRoot states old) (childRemoveNotRoot states old)
