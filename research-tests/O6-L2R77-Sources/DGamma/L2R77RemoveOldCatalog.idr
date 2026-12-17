module DGamma.L2R77RemoveOldCatalog

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Effects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R26WordBirth
import DGamma.L2R32PrefixCausality
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75OldPacketRoot
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76OldRemovePairSplit
import DGamma.L2R76RemoveLateRoot
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77CatalogAcrossCut
import DGamma.L2R77RemoveRootSlots

%default total
%unbound_implicits off

||| The row immediately after the retained prefix catalog comes from
||| the exact old c+5 checked birth. The intervening Remove adds no row.
export
0 removeOldCatalog : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  scanRootCatalog 0 (originalMacroTrail actual) =
    scanRootCatalog 0 (nativeTrailOfChain (removePairPrefix actual (mixedCut middle))) ++
    MkRootCatalogEntry (locatedActionOrdinal (oldPacketRoot actual)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
    scanRootCatalog (S (S (transitionCount (removePairPrefix actual (mixedCut middle))))) (oldRemainderTrail (restoredSquare actual))
removeOldCatalog {actual} middle =
  trans (catalogAcrossCut (fst fixtureDictionaries) (snd fixtureDictionaries) (passageComponent (reachedPassage actual))
    (removePairPrefix actual (mixedCut middle))
    (MoreTransitions
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag (fourCutRemoveStep actual (mixedCut middle)))
      (MoreTransitions (removeLateRoot actual) (oldRemainder (restoredSquare actual))))
    (originalMacroTrail actual) (oldRemovePairSplit actual (mixedCut middle)))
    (cong (scanRootCatalog 0 (nativeTrailOfChain (removePairPrefix actual (mixedCut middle))) ++) afterCut)
  where
    0 afterCut : scanRootCatalog (S (transitionCount (removePairPrefix actual (mixedCut middle))))
      (nativeTrailOfChain (MoreTransitions (removeLateRoot actual) (oldRemainder (restoredSquare actual)))) =
      MkRootCatalogEntry (locatedActionOrdinal (oldPacketRoot actual)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
      scanRootCatalog (S (S (transitionCount (removePairPrefix actual (mixedCut middle))))) (oldRemainderTrail (restoredSquare actual))
    afterCut = rewrite fst (removeRootSlots middle) in
      cong (MkRootCatalogEntry (S (transitionCount (removePairPrefix actual (mixedCut middle))))
        (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::)
      (sym (nativeTailAt (oldRemainderTrail (restoredSquare actual))))
      where
        0 nativeTailAt : {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> {tail : Transitions a b} ->
          (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tail) ->
          scanRootCatalog (S (S (transitionCount (removePairPrefix actual (mixedCut middle))))) trail =
          scanRootCatalog (S (S (transitionCount (removePairPrefix actual (mixedCut middle))))) (nativeTrailOfChain tail)
        nativeTailAt trail = cong (scanRootCatalog (S (S (transitionCount (removePairPrefix actual (mixedCut middle)))))) (nativeResearchTapeExact trail)
