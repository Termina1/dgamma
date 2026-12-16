module DGamma.L2R98NativeEndAfterControls

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R97ReachedNativeFinish
import DGamma.L2R98LifecycleTailAfterControls
import DGamma.L2R98NativeRemoveAt
import DGamma.L2R98ReachedNativeLifecycleTail
import DGamma.L2R98ReachedNativeRemove
import DGamma.L2R98RootOnlyFrame

%default total
%unbound_implicits off

||| Read the already reached Remove endpoint, paired with the original
||| literal packet end. Transfer acceptance, not equality of decisions,
||| from that Remove to the requested observing dictionaries.
export
nativeEndAfterControls : (0 observeName : DecEq Nat) -> (0 observeKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z, current : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) a} ->
  {0 spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming} ->
  (controls : ReachedNativeControls sn sk root moving child spine current) ->
  LifecycleTailAfterControls controls ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (RootOnlyFrame root moving z next, registryWellFormed @{observeName} @{observeKey} next = True))
nativeEndAfterControls observeName observeKey
    (NativeControlsReached _ _ _ _ _ _ (NativeFinishReached _ _ _ _ _ _)) lifecycle =
  case lifecycle of
    NativeLifecycleTailReached _ _ _ _ _ _ (NativeRemoveReached removeEdge _ _ next actual) =>
      Element next (removeSuccessorFrame actual,
        transferRegistryAcceptance (fst (packetEdgeDictionaries removeEdge)) observeName
          (snd (packetEdgeDictionaries removeEdge)) observeKey next (removeTargetValid actual))
