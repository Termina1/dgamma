module DGamma.L2R99RunScreenedNativeRelocation

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95NativeRootApartFromChild
import DGamma.L2R95NativeRootApartFromOwner
import DGamma.L2R95RunNativeScreenedRoot
import DGamma.L2R99ObserveOriginalChild
import DGamma.L2R99RelocatedNativePacket
import DGamma.L2R99RunOriginalChildPacket
import DGamma.L2R99ScreenedNativeRelocation

%default total
%unbound_implicits off

||| Consume one literal R95 outcome at the supplied cut. The failed shape
||| is returned unchanged. On success take that spine's actual first edge
||| and forwarded tail, with R95's value, decisions and exact exclusions.
export
runScreenedNativeRelocation : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) tape) ->
  Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut))
    (ScreenedNativeRelocation (fst (packetEdgeDictionaries (locatedTransition birth)))
      (snd (packetEdgeDictionaries (locatedTransition birth))) root comp
      (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst (packetEdgeDictionaries (locatedTransition birth)))
        (snd (packetEdgeDictionaries (locatedTransition birth))) comp ordinal prior)
      (cutTrail cut) (locatedTransition birth))
runScreenedNativeRelocation {root} {comp} birth {ordinal} cut prior {initialName} {initialKey} initialValid unique =
  case runNativeScreenedRoot birth cut prior {initialName} {initialKey} initialValid unique of
    Left refusal => Left refusal
    Right (Element (spine, early) auth) => Right (consumeSuccess spine early auth
      (nativeRootApartFromOwner birth cut spine) (nativeRootApartFromChild birth cut spine unique))
  where
    consumeSuccess : {0 suffix : Transitions (cutState cut) (actionBeforeState birth)} ->
      {0 literal : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) suffix} ->
      (spine : SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
        (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) literal BirthInput) ->
      (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 auth : (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst (packetEdgeDictionaries (locatedTransition birth)))
          (snd (packetEdgeDictionaries (locatedTransition birth))) comp ordinal prior = True,
        checkedApplyAction @{fst (packetEdgeDictionaries (locatedTransition birth))}
          @{snd (packetEdgeDictionaries (locatedTransition birth))} (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early))) ->
      (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
      ScreenedNativeRelocation (fst (packetEdgeDictionaries (locatedTransition birth)))
        (snd (packetEdgeDictionaries (locatedTransition birth))) root comp
        (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst (packetEdgeDictionaries (locatedTransition birth)))
          (snd (packetEdgeDictionaries (locatedTransition birth))) comp ordinal prior)
        literal (locatedTransition birth)
    consumeSuccess (SlotScanStep {rest} {later} original seen frame residual) early auth notOwner notChild =
      ScreenedNativePacketReached {rest} {later} {seen} {frame} {tail = residual} (fst auth)
        (runOriginalChildPacket (fst (packetEdgeDictionaries (locatedTransition birth)))
          (snd (packetEdgeDictionaries (locatedTransition birth))) {root} {moving = comp}
          original (observeOriginalChild original seen) residual early (snd auth) notOwner notChild
          (locatedTransition birth) (locatedAction birth))
