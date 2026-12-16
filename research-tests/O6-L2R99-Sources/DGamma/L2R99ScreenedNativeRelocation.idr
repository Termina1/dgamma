module DGamma.L2R99ScreenedNativeRelocation

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R99RelocatedNativePacket

%default total
%unbound_implicits off

||| Tie the complete run to the literal first slot and its residual on
||| the exact original cut trail, with that cut's positive whole screen.
public export
data ScreenedNativeRelocation : (0 sn : DecEq Nat) -> (0 sk : DecEq Bool) -> (0 root : Nat) ->
  (0 moving : Component Bool (\_ => Unit) Unit String) -> (0 screen : Bool) ->
  {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  (0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) ->
  (0 lateEdge : Transition z late) -> Type where
  ScreenedNativePacketReached : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
    {0 moving : Component Bool (\_ => Unit) Unit String} -> {0 screen : Bool} ->
    {0 a, b, z, late, early : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 rest : Transitions b z} ->
    {0 later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest} ->
    {0 original : Transition a b} -> {0 seen : PacketEdge ChildBirth original} ->
    {0 frame : SlotScanFrame sn sk moving ChildBirth original BirthInput} ->
    {0 tail : SlotScanSpine sn sk moving (Just OwnerBegin) later (frameForward frame)} ->
    {0 observation : OriginalChildObservation original} -> {0 lateEdge : Transition z late} ->
    (0 screenPassed : screen = True) ->
    RelocatedNativePacket sn sk sn sk root moving original observation tail early lateEdge ->
    ScreenedNativeRelocation sn sk root moving screen (DGamma.CP3.AvailabilityStep a original rest later) lateEdge
