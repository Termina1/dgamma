module DGamma.L2R74MovedCoordinates

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R74OldPacketTrail
import DGamma.L2R74OldQuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R74OldCatalogSplit
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R74AnchorAtJoinedRoot
import DGamma.L2R74TargetAtJoinedRoot
import DGamma.L2R74TargetRows

%default total
%unbound_implicits off

||| Same real selected anchor and same full ordered target on the exact
||| R72 restoration, even if the selected root inherits rather than seeds
||| the maximum. No whole-scan premise is needed for these numeric facts.
export
0 movedCoordinates :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (oldPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual)) + 5) =
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual))),
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (oldPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual)) + 5) =
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (transitionCount (passagePrefix (reachedPassage actual))))
movedCoordinates {first} {oldEnd} {newEnd} actual@(MkRestoredPassage oldStates newStates passage Refl _ _ square) =
  (anchorMatch, trans oldTarget (trans (cong (\anchor => targetRows (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage))
    anchor (scanRootCatalog 0 (passagePrefixTrail passage))) anchorMatch) (sym newTarget)))
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 old : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (oldPacketTape oldStates newStates passage)
    old = oldPacketTrail oldStates newStates passage

    0 new : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (restoredPacketTape oldStates newStates passage)
    new = restoredPacketTrail oldStates newStates passage

    0 oldLater : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    oldLater = scanRootCatalog (S (cut + 5)) (oldRemainderTrail square)

    0 newLater : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    newLater = scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail passage)

    0 newAt : (slot : Nat) -> RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    newAt slot = MkRootCatalogEntry slot (passageRoot passage) (passageComponent passage)

    0 anchorMatch : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) old (cut + 5) =
      anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) new cut
    anchorMatch = trans (anchorAtJoinedRoot (oldQuietExtension actual) (passagePrefixTrail passage) old
      (passageRoot passage) (passageComponent passage) 5 oldLater (oldCatalogSplit oldStates newStates passage square))
      (trans (sym (anchorAtJoinedRoot (newQuietExtension actual) (passagePrefixTrail passage) new
        (passageRoot passage) (passageComponent passage) 0 newLater
        (trans (newCatalogSplit oldStates newStates passage)
          (cong (\slot => scanRootCatalog 0 (passagePrefixTrail passage) ++ newAt slot :: newLater) (sym (plusZeroRightNeutral cut))))))
        (cong (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) new) (plusZeroRightNeutral cut)))

    0 oldTarget : targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) old (cut + 5) =
      targetRows (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage))
        (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) old (cut + 5)) (scanRootCatalog 0 (passagePrefixTrail passage))
    oldTarget = targetAtJoinedRoot (oldQuietExtension actual) (passagePrefixTrail passage) old (newAt (cut + 5)) oldLater
      (oldCatalogSplit oldStates newStates passage square)

    0 newTarget : targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) new cut =
      targetRows (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage))
        (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) new cut) (scanRootCatalog 0 (passagePrefixTrail passage))
    newTarget = targetAtJoinedRoot (newQuietExtension actual) (passagePrefixTrail passage) new (newAt cut) newLater
      (newCatalogSplit oldStates newStates passage)
