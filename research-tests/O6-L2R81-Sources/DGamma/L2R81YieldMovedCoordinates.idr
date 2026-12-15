module DGamma.L2R81YieldMovedCoordinates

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
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81YieldSelectedEntry
import DGamma.L2R81QuietJoinedCoordinates

%default total
%unbound_implicits off

||| The selected k=1 Root has the same inherited anchor and target as the
||| actual restored Root. The observations need not be recomputed by replay.
export
0 yieldMovedCoordinates :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (completed : FirstFourPacketLegs actual) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
      (transitionCount (passagePrefix (reachedPassage actual)) + 1) =
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual))),
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
      (transitionCount (passagePrefix (reachedPassage actual)) + 1) =
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual))))
yieldMovedCoordinates {actual} completed = case yieldSelectedEntry completed of
  (later ** split) => replace {p = observations} (plusZeroRightNeutral cut)
    (quietJoinedCoordinates (mixedYieldQuietExtension (reachedOne completed) (exactBeginReplay completed)) (newQuietExtension actual)
      (passagePrefixTrail (reachedPassage actual)) (mixedPacketTrail (reachedOne completed)) (nativeRestored actual)
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) 1 0 later afterRestored split restoredSplit)
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix (reachedPassage actual))

    0 nativeRestored : (a : RestoredPassage run root comp newEnd) ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit)
        (restoredPacketTape (oldFamily a) (newFamily a) (reachedPassage a))
    nativeRestored a = restoredPacketTrail (oldFamily a) (newFamily a) (reachedPassage a)

    0 observations : Nat -> Type
    observations reached =
      (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed)) (cut + 1) =
       anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeRestored actual) reached,
       targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed)) (cut + 1) =
       targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeRestored actual) reached)

    0 afterRestored : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    afterRestored = scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail (reachedPassage actual))

    0 restoredSplit : scanRootCatalog 0 (nativeRestored actual) = scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++
      MkRootCatalogEntry (cut + 0) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) :: afterRestored
    restoredSplit = trans (newCatalogSplit (oldFamily actual) (newFamily actual) (reachedPassage actual))
      (cong (\ordinal => scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++
        MkRootCatalogEntry ordinal (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) :: afterRestored)
        (sym (plusZeroRightNeutral cut)))
