module DGamma.L2R74PacketMovedBirths

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R7CatalogBirth
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldPacketTrail
import DGamma.L2R74OldCatalogSplit
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R74NativeJoinMember

%default total
%unbound_implicits off

||| Decode the two actual native OInsert occurrences by their own
||| generated catalog members. Their cuts are exactly c+5 and c.
export
0 packetMovedBirths :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (CatalogBirthAt Nat Bool Unit String (\_ => Unit)
    (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + 5)
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))) 0 run,
   CatalogBirthAt Nat Bool Unit String (\_ => Unit)
    (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)))
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))) 0
    (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual)))
packetMovedBirths (MkRestoredPassage oldStates newStates passage Refl _ _ square) =
  (scanCatalogBirth 0 (oldPacketTrail oldStates newStates passage) (row (cut + 5))
    (fst (nativeJoinMember (oldPacketTrail oldStates newStates passage) prior
      (scanRootCatalog (S (cut + 5)) (oldRemainderTrail square)) (row (cut + 5)) (oldCatalogSplit oldStates newStates passage square))),
   scanCatalogBirth 0 (restoredPacketTrail oldStates newStates passage) (row cut)
    (fst (nativeJoinMember (restoredPacketTrail oldStates newStates passage) prior
      (scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail passage)) (row cut) (newCatalogSplit oldStates newStates passage))))
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 row : Nat -> RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    row slot = MkRootCatalogEntry slot (passageRoot passage) (passageComponent passage)

    0 prior : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    prior = scanRootCatalog 0 (passagePrefixTrail passage)
