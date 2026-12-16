module DGamma.L2R95NativeCutAbsent

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95NativeLateRootAbsent
import DGamma.L2R95BackwardNativeAbsence
import DGamma.L2R95NativeRootApartFromOwner

%default total
%unbound_implicits off

||| On this exact recognized cut the only extra name premise is root /= 5.
||| The checked packet and original late Root supply the Owner2 exclusion.
export
0 nativeCutAbsent : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {0 ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 spine : SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) (cutTrail cut) BirthInput) ->
  (0 notChild : Not (root = 5)) ->
  lookupFiber @{fst (packetEdgeDictionaries (locatedTransition birth))} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry (cutState cut)) = Nothing
nativeCutAbsent {root} {comp} birth cut spine notChild =
  backwardNativeAbsence (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp root
    (nativeRootApartFromOwner birth cut spine) notChild spine
    (nativeLateRootAbsent root comp (locatedTransition birth) (locatedAction birth))
