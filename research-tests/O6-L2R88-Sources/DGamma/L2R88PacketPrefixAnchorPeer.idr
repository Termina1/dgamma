module DGamma.L2R88PacketPrefixAnchorPeer

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R23GroupRanks
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R82CatalogMemberRank
import DGamma.L2R82CatalogReadMember
import DGamma.L2R82CatalogSplicePeer
import DGamma.L2R82CatalogThroughRank
import DGamma.L2R82ConcatThroughSplice
import DGamma.L2R88PrefixInventoryAnchor
import DGamma.L2R88PrefixReleaseSaturated
import DGamma.L2R88PacketCatalogSplices

%default total
%unbound_implicits off

||| Follow any restored catalog occurrence back to its original rank.
||| The eligible ordered release inputs, scanned on the same prefix, agree
||| through that rank: the selected row's two bounds saturate that prefix.
export
0 packetPrefixAnchorPeer :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (query : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
  (0 member : Elem query (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)))) ->
  (peer : RootCatalogEntry Nat Bool Unit String (\_ => Unit) **
    (Elem peer (scanRootCatalog 0 (originalMacroTrail actual)),
     prefixInventoryAnchor (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail (reachedPassage actual))
        (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))) (catalogOrdinal query) =
     prefixInventoryAnchor (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail (reachedPassage actual))
        (scanRootCatalog 0 (originalMacroTrail actual)) (catalogOrdinal peer)))
packetPrefixAnchorPeer actual query member = case catalogMemberRank restoredRows query member of
  (rank ** atNew) => case catalogSplicePeer prior later newBirth oldBirth rank query
      (trans (sym (cong (\rows => head' (drop rank rows)) newSplice)) atNew) of
    (peer ** (atOld, _)) => pairAtRank rank peer atNew
      (trans (cong (\rows => head' (drop rank rows)) oldSplice) atOld)
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix (reachedPassage actual))

    0 prior : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    prior = scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))

    0 later : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    later = scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail (reachedPassage actual))

    0 oldBirth : RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    oldBirth = MkRootCatalogEntry (cut + 5) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))

    0 newBirth : RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    newBirth = MkRootCatalogEntry cut (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))

    0 restoredRows : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    restoredRows = scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))

    0 originalRows : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    originalRows = scanRootCatalog 0 (originalMacroTrail actual)

    0 oldSplice : originalRows = prior ++ oldBirth :: later
    oldSplice = fst (packetCatalogSplices actual)

    0 newSplice : restoredRows = prior ++ newBirth :: later
    newSplice = snd (packetCatalogSplices actual)

    scan : RootCatalogEntry Nat Bool Unit String (\_ => Unit) -> List Nat
    scan e = scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
      (catalogComponent e) 0 (catalogOrdinal e) (passagePrefixTrail (reachedPassage actual))

    0 pairAtRank : (rank : Nat) -> (peer : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
      (0 atNew : head' (drop rank restoredRows) = Just query) -> (0 atOld : head' (drop rank originalRows) = Just peer) ->
      (oldRow : RootCatalogEntry Nat Bool Unit String (\_ => Unit) **
        (Elem oldRow originalRows,
         prefixInventoryAnchor (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail (reachedPassage actual))
           restoredRows (catalogOrdinal query) =
         prefixInventoryAnchor (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail (reachedPassage actual))
           originalRows (catalogOrdinal oldRow)))
    pairAtRank rank peer atNew atOld = (peer ** (catalogReadMember originalRows rank peer atOld,
      cong lastReleaseCut (trans
        (cong (concatMap scan) (trans (catalogThroughRank
          (nativeSlotOrder 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))) rank query atNew)
          (cong (take (S rank)) newSplice)))
        (trans (concatThroughSplice scan scan prior later newBirth oldBirth (S rank) (\_ => Refl)
          (sym (prefixReleaseSaturated (fst fixtureDictionaries) (snd fixtureDictionaries)
            (passageComponent (reachedPassage actual)) (passagePrefixTrail (reachedPassage actual)) 5)))
          (sym (cong (concatMap scan) (trans (catalogThroughRank (nativeSlotOrder 0 (originalMacroTrail actual)) rank peer atOld)
            (cong (take (S rank)) oldSplice))))))))
