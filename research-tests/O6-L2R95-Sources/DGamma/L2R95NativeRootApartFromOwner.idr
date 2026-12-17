module DGamma.L2R95NativeRootApartFromOwner

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95NativeLateRootAbsent
import DGamma.L2R95OwnerAtPacketEnd

%default total
%unbound_implicits off

||| Owner2 survives to the original late Root's source, where the moving
||| name is absent. This exclusion does not use or assume uniqueness.
export
0 nativeRootApartFromOwner : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {0 ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 spine : SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) (cutTrail cut) BirthInput) -> Not (root = 2)
nativeRootApartFromOwner {root} {comp} birth cut spine same =
  case ownerAtPacketEnd (fst (packetEdgeDictionaries (locatedTransition birth)))
      (snd (packetEdgeDictionaries (locatedTransition birth))) comp spine of
    (row ** found) => absurd (trans (sym found) (replace
      {p = \wanted => lookupFiber @{fst (packetEdgeDictionaries (locatedTransition birth))}
        wanted (registry (actionBeforeState birth)) = Nothing} same
      (nativeLateRootAbsent root comp (locatedTransition birth) (locatedAction birth))))
