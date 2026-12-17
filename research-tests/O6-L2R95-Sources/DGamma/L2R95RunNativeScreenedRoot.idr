module DGamma.L2R95RunNativeScreenedRoot

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R86RunGuardedRoot
import DGamma.L2R91ExactScreenPermission
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95ScreenNativeWholePrefix
import DGamma.L2R95NativeRootApartFromChild
import DGamma.L2R95NativeCutAbsent
import DGamma.L2R95NativeCutValidity

%default total
%unbound_implicits off

||| On the original shape-success arm run precisely one early Root at the
||| proposed cut. The initial invariant and original uniqueness stay explicit;
||| no packet replay, restored forcing, or fixture configuration is inferred.
export
runNativeScreenedRoot : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) tape) ->
  Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut))
    (Subset (SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
      (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) (cutTrail cut) BirthInput,
      SystemState Nat Bool (\_ => Unit) Unit String) (\answer =>
        (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst (packetEdgeDictionaries (locatedTransition birth)))
          (snd (packetEdgeDictionaries (locatedTransition birth))) comp ordinal prior = True,
         checkedApplyAction @{fst (packetEdgeDictionaries (locatedTransition birth))}
          @{snd (packetEdgeDictionaries (locatedTransition birth))} (OInsert root Root comp) (cutState cut) = Just (OInsertTag, snd answer))))
runNativeScreenedRoot {root} {comp} birth cut prior {initialName} {initialKey} initialValid unique =
  case screenNativeWholePrefix birth cut prior of
    Left mismatch => Left mismatch
    Right (Element spine positive) =>
      case runGuardedRoot (fst (packetEdgeDictionaries (locatedTransition birth)))
          (snd (packetEdgeDictionaries (locatedTransition birth))) root comp (cutState cut)
          (nativeCutAbsent birth cut spine (nativeRootApartFromChild birth cut spine unique))
          (exactScreenPermission (fst (packetEdgeDictionaries (locatedTransition birth)))
            (snd (packetEdgeDictionaries (locatedTransition birth))) comp cut prior positive)
          (nativeCutValidity initialName (fst (packetEdgeDictionaries (locatedTransition birth)))
            initialKey (snd (packetEdgeDictionaries (locatedTransition birth))) cut initialValid) of
        Element early checked => Right (Element (spine, early) (positive, checked))
