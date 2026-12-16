module DGamma.L2R98RestoreAgainstActualLateRoot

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
import DGamma.L2R95NativeCheckedTargetValid
import DGamma.L2R95NativeLateRootAbsent
import DGamma.L2R95NativeLookupObservation
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R98CompareActualLateRoot
import DGamma.L2R98LifecycleTailAfterControls
import DGamma.L2R98NativeEndAfterControls
import DGamma.L2R98RestoreFromReachedChild
import DGamma.L2R98RootOnlyFrame

%default total
%unbound_implicits off

||| Given the actual checked late Root at the original literal packet
||| end, read its absence guard there and compare its observed target to
||| the single reached controls→Retire→Remove result. The reached Child5
||| frame, its validity and the name exclusions are still inputs.
export
restoreAgainstActualLateRoot : (0 previousName : DecEq Nat) -> (0 previousKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) a} ->
  (spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (0 frame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) a current) ->
  (0 valid : registryWellFormed @{previousName} @{previousKey} current = True) ->
  (lateEdge : Transition z late) -> (0 label : transitionAction lateEdge = OInsert root Root moving) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (RootOnlyFrame root moving z next, runtimeSnapshot next = runtimeSnapshot late,
     registryWellFormed @{fst (packetEdgeDictionaries lateEdge)} @{snd (packetEdgeDictionaries lateEdge)} next = True,
     registryWellFormed @{fst (packetEdgeDictionaries lateEdge)} @{snd (packetEdgeDictionaries lateEdge)} late = True))
restoreAgainstActualLateRoot previousName previousKey {sn} {root} {moving} {child} {z}
    spine current notOwner notChild frame valid lateEdge label =
  case restoreFromReachedChild previousName previousKey {moving} {child} spine current notOwner notChild frame valid absent of
    (controls ** lifecycle) =>
      case nativeEndAfterControls (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge)) controls lifecycle of
        Element next readback => Element next (fst readback, compareActualLateRoot root moving lateEdge label next (fst readback), snd readback,
          nativeCheckedTargetValid (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge)) lateEdge)
  where
    0 absent : lookupFiber @{sn} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      root (registry z) = Nothing
    absent = trans (nativeLookupObservation sn (fst (packetEdgeDictionaries lateEdge)) root z)
      (nativeLateRootAbsent root moving lateEdge label)
