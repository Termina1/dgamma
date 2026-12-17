module DGamma.L2R88PacketCatalogSplices

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74OldPacketTrail
import DGamma.L2R74OldCatalogSplit
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R74PacketSuffixCatalog
import DGamma.L2R75OriginalMacroTrail

%default total
%unbound_implicits off

||| On the original and restored native tapes, the ordered catalogs
||| differ by exactly the selected row's physical birth slot. The common
||| suffix includes actual rows with their payloads and physical ordinals.
export
0 packetCatalogSplices :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (scanRootCatalog 0 (originalMacroTrail actual) =
    scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++
      (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + 5)
         (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
       scanRootCatalog (S (transitionCount (passagePrefix (reachedPassage actual)) + 5))
         (passageNewSuffixTrail (reachedPassage actual))),
   scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) =
    scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++
      (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)))
         (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
       scanRootCatalog (S (transitionCount (passagePrefix (reachedPassage actual)) + 5))
         (passageNewSuffixTrail (reachedPassage actual))))
packetCatalogSplices {first} {oldEnd} (MkRestoredPassage oldStates newStates passage originalExact _ _ square) =
  (originalAt _ originalExact, newCatalogSplit oldStates newStates passage)
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 originalAt : (tape : Transitions first oldEnd) -> (0 eq : oldPacketTape oldStates newStates passage = tape) ->
      scanRootCatalog 0 (replace
        {p = \run => DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run}
        eq (oldPacketTrail oldStates newStates passage)) =
      scanRootCatalog 0 (passagePrefixTrail passage) ++
        (MkRootCatalogEntry (cut + 5) (passageRoot passage) (passageComponent passage) ::
         scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail passage))
    originalAt _ Refl = trans (oldCatalogSplit oldStates newStates passage square)
      (cong (\rows => scanRootCatalog 0 (passagePrefixTrail passage) ++
        (MkRootCatalogEntry (cut + 5) (passageRoot passage) (passageComponent passage) :: rows))
        (packetSuffixCatalog oldStates newStates passage square (S (cut + 5))))
