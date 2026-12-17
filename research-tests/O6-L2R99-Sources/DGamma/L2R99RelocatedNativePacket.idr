module DGamma.L2R99RelocatedNativePacket

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R90ChildRootFrame
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R98LifecycleTailAfterControls
import DGamma.L2R98NativeEndAfterControls
import DGamma.L2R98RootOnlyFrame
import DGamma.L2R99OriginalChildObservation

%default total
%unbound_implicits off

||| All five reached checks: the Child check, linked Begin/Finish, and
||| their linked Retire/Remove. Retain the literal originals and both Root
||| boundaries. Endpoint proofs refer to the Remove stored in the run.
public export
data RelocatedNativePacket : (0 en : DecEq Nat) -> (0 ek : DecEq Bool) ->
  (0 sn : DecEq Nat) -> (0 sk : DecEq Bool) -> (0 root : Nat) ->
  (0 moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, b, z, late : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions b z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) b} ->
  (0 original : Transition a b) -> (0 observation : OriginalChildObservation original) ->
  (0 spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming) ->
  (0 early : SystemState Nat Bool (\_ => Unit) Unit String) -> (0 lateEdge : Transition z late) -> Type where
  NativePacketRelocated : (en : DecEq Nat) -> (ek : DecEq Bool) ->
    {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
    {0 moving : Component Bool (\_ => Unit) Unit String} ->
    {0 a, b, z, late : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions b z} ->
    {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
    {0 incoming : SlotInput sn (Just OwnerBegin) b} ->
    (original : Transition a b) -> (observation : OriginalChildObservation original) ->
    (spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming) ->
    (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 earlyChecked : checkedApplyAction @{en} @{ek} (OInsert root Root moving) a = Just (OInsertTag, early)) ->
    (lateEdge : Transition z late) -> (0 lateAction : transitionAction lateEdge = OInsert root Root moving) ->
    (childTarget : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 childChecked : checkedApplyAction @{fst (packetEdgeDictionaries original)} @{snd (packetEdgeDictionaries original)}
      (OInsert 5 (ChildOf 2) (observedChild observation)) early = Just (OInsertTag, childTarget)) ->
    (0 childFrame : ChildRootFrame root moving (freshFiber (observedChild observation) (ChildOf 2)) b childTarget) ->
    (0 childValid : registryWellFormed @{fst (packetEdgeDictionaries original)} @{snd (packetEdgeDictionaries original)} childTarget = True) ->
    (controls : ReachedNativeControls sn sk root moving (observedChild observation) spine childTarget) ->
    (lifecycle : LifecycleTailAfterControls controls) ->
    (0 sameOrderedSnapshot : runtimeSnapshot (Subset.fst (nativeEndAfterControls
      (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge)) controls lifecycle)) = runtimeSnapshot late) ->
    (0 lateTargetValid : registryWellFormed @{fst (packetEdgeDictionaries lateEdge)} @{snd (packetEdgeDictionaries lateEdge)} late = True) ->
    RelocatedNativePacket en ek sn sk root moving original observation spine early lateEdge
