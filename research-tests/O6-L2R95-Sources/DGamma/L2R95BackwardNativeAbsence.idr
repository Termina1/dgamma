module DGamma.L2R95BackwardNativeAbsence

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95NativeForeignEdge
import DGamma.L2R95PacketEdgeForeign

%default total
%unbound_implicits off

||| Follow the existing spine backwards with both exclusions, transferring
||| a Nothing result at the literal endpoint to the literal source.
export
0 backwardNativeAbsence : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 cursor : Maybe PacketSlot} -> {0 input : SlotInput ne cursor a} -> (root : Nat) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (0 spine : SlotScanSpine ne ke moving cursor trail input) ->
  (0 late : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry z) = Nothing) ->
  lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry a) = Nothing
backwardNativeAbsence ne ke moving root notOwner notChild SlotScanEnd late = late
backwardNativeAbsence ne ke moving root notOwner notChild (SlotScanStep edge seen _ tail) late =
  trans (sym (nativeForeignEdge ne root edge (packetEdgeForeign root notOwner notChild edge seen)))
    (backwardNativeAbsence ne ke moving root notOwner notChild tail late)
