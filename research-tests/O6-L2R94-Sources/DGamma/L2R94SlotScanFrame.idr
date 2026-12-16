module DGamma.L2R94SlotScanFrame

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R94SlotInput

%default total
%unbound_implicits off

||| One slot owns both its local scanner proof and the next source read.
||| The edge index is the input edge; the backwards map expects permission
||| at its actual destination, not at a second computed state.
public export
record SlotScanFrame (scanName : DecEq Nat) (scanKey : DecEq Bool)
    (moving : Component Bool (\_ => Unit) Unit String)
    {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String}
    (slot : PacketSlot) (0 edge : Transition a b) (0 incoming : SlotInput scanName (Just slot) a) where
  constructor MkSlotScanFrame
  0 frameNonRoot : rootInputAtSource Nat Bool Unit String (\_ => Unit) scanName (transitionAction edge) a = False
  0 frameBack : (0 later : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving b = True) ->
    rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving a = True
  0 frameForward : SlotInput scanName (nextPacketSlot slot) b
