module DGamma.L2R95NativeRootApartFromChild

import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95NativePacketChildOccurrence

%default total
%unbound_implicits off

||| Unlike Owner2, Child5 may be absent late. Compare the two real original
||| birth coordinates only under explicit uniqueness capital for this tape.
export
0 nativeRootApartFromChild : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 spine : SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) (cutTrail cut) BirthInput) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) tape) ->
  Not (root = 5)
nativeRootApartFromChild {comp} birth cut spine unique Refl =
  case nativePacketChildOccurrence birth cut spine of
    (child ** (site ** (_, earlier))) => notSelf (locatedActionOrdinal site)
      (replace {p = \n => LT (locatedActionOrdinal site) n}
        (sym (uniqueInsertionPosition unique 5 (ChildOf 2) Root child comp site birth)) earlier)
  where
    0 notSelf : (n : Nat) -> Not (LT n n)
    notSelf Z p = succNotLTEzero p
    notSelf (S n) (LTESucc p) = notSelf n p
