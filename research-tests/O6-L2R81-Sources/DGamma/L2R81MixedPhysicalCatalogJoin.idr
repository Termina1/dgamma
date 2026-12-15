module DGamma.L2R81MixedPhysicalCatalogJoin

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18ReleaseInterval
import DGamma.L2R26WordBirth
import DGamma.L2R32PrefixCausality
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R77MixedRootEdge
import DGamma.L2R77CatalogAcrossCut
import DGamma.L2R77CatalogNativeHead
import DGamma.L2R77PrefixCatalogExact
import DGamma.L2R81MixedLeadCatalogQuiet

%default total
%unbound_implicits off

||| Unary projection at an arbitrary reached interior slot: retain just
||| the common earlier catalog and its actual selected birth. No paired
||| catalog equality or new packet execution is needed.
export
0 mixedPhysicalCatalogJoin :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} -> (middle : MixedPacketRead actual slot) ->
  (after : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit)) **
    scanRootCatalog 0 (mixedPacketTrail middle) = scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++
      MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + S (finToNat slot))
        (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) :: after)
mixedPhysicalCatalogJoin {first} {actual} {slot} middle =
  (scanRootCatalog (S count) (nativeTrailOfChain tail) ** trans full (cong2 (++) before afterRoot))
  where
    0 retained : Transitions first (segmentState (mixedCut middle))
    retained = appendTransitions (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle))

    0 count : Nat
    count = transitionCount retained

    0 tail : Transitions (mixedInserted middle) (replayedEnd (mixedSuffix middle))
    tail = appendTransitions (replayedTape (mixedCoreRest middle)) (replayedTape (mixedSuffix middle))

    0 full : scanRootCatalog 0 (mixedPacketTrail middle) = scanRootCatalog 0 (nativeTrailOfChain retained) ++
      scanRootCatalog count (nativeTrailOfChain (MoreTransitions (mixedRootEdge middle) tail))
    full = catalogAcrossCut (fst fixtureDictionaries) (snd fixtureDictionaries) (passageComponent (reachedPassage actual))
      retained (MoreTransitions (mixedRootEdge middle) tail) (mixedPacketTrail middle) Refl

    0 before : scanRootCatalog 0 (nativeTrailOfChain retained) = scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))
    before = trans (catalogOnNativeAppend (fst fixtureDictionaries) (snd fixtureDictionaries) (passageComponent (reachedPassage actual))
      (passagePrefixTrail (reachedPassage actual)) (nativeTrailOfChain (segmentLeft (mixedCut middle))) (nativeTrailOfChain retained))
      (trans (cong (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++)
        (mixedLeadCatalogQuiet actual (mixedCut middle) (transitionCount (passagePrefix (reachedPassage actual)))))
        (appendNilRightNeutral (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))))

    0 afterRoot : scanRootCatalog count (nativeTrailOfChain (MoreTransitions (mixedRootEdge middle) tail)) =
      MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + S (finToNat slot))
        (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) :: scanRootCatalog (S count) (nativeTrailOfChain tail)
    afterRoot = trans (catalogNativeHead (mixedRootEdge middle) tail count)
      (cong (\at => MkRootCatalogEntry at (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
        scanRootCatalog (S count) (nativeTrailOfChain tail))
        (trans (releaseAppendCount (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)))
          (cong (transitionCount (passagePrefix (reachedPassage actual)) +) (segmentOffset (mixedCut middle)))))
