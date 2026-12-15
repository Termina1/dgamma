module DGamma.L2R81MixedCoordinatesFromRestoration

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74QuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R81MixedPhysicalCatalogJoin
import DGamma.L2R81QuietJoinedCoordinates

%default total
%unbound_implicits off

||| A successfully reached quiet mixed interior reads the restored
||| anchor and target at its own physical birth. No quietness is assumed
||| for successful replays outside the caller's supplied certificate.
export
0 mixedCoordinatesFromRestoration :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} -> (middle : MixedPacketRead actual slot) ->
  (0 quiet : QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape middle)) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)
      (transitionCount (passagePrefix (reachedPassage actual)) + S (finToNat slot)) =
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual))),
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)
      (transitionCount (passagePrefix (reachedPassage actual)) + S (finToNat slot)) =
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual))))
mixedCoordinatesFromRestoration {actual} {slot} middle quiet = case mixedPhysicalCatalogJoin middle of
  (later ** split) => replace {p = observations} (plusZeroRightNeutral cut)
    (quietJoinedCoordinates quiet (newQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
      (mixedPacketTrail middle) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (S (finToNat slot)) 0 later afterRestored split restoredSplit)
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix (reachedPassage actual))

    0 observations : Nat -> Type
    observations reached =
      (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) (cut + S (finToNat slot)) =
       anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) reached,
       targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) (cut + S (finToNat slot)) =
       targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) reached)

    0 afterRestored : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    afterRestored = scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail (reachedPassage actual))

    0 restoredSplit : scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) =
      scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++
      MkRootCatalogEntry (cut + 0) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) :: afterRestored
    restoredSplit = trans (newCatalogSplit (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (cong (\ordinal => scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++
        MkRootCatalogEntry ordinal (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) :: afterRestored)
        (sym (plusZeroRightNeutral cut)))
