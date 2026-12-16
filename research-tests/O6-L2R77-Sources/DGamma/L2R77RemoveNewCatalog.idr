module DGamma.L2R77RemoveNewCatalog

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
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R76MixedRemoveRead
import DGamma.L2R76MixedRemovePairSplit
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77CatalogAcrossCut
import DGamma.L2R77CatalogNativeHead
import DGamma.L2R77RemoveRootSlots

%default total
%unbound_implicits off

||| The row at the same catalog join now comes from the actual c+4 Root.
||| The reached native Remove, not a matching name, leaves that rank fixed.
export
0 removeNewCatalog : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  scanRootCatalog 0 (mixedPacketTrail middle) =
    scanRootCatalog 0 (nativeTrailOfChain (removePairPrefix actual (mixedCut middle))) ++
    MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence middle)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
    scanRootCatalog (S (S (transitionCount (removePairPrefix actual (mixedCut middle))))) (replayedTrail (mixedSuffix middle))
removeNewCatalog {actual} middle = case mixedRemoveRead middle of
  (edge ** (split, action, _)) =>
    trans (catalogAcrossCut (fst fixtureDictionaries) (snd fixtureDictionaries) (passageComponent (reachedPassage actual))
      (removePairPrefix actual (mixedCut middle))
      (MoreTransitions early (MoreTransitions edge (replayedTape (mixedSuffix middle))))
      (mixedPacketTrail middle) (mixedRemovePairSplit middle edge split))
      (cong (scanRootCatalog 0 (nativeTrailOfChain (removePairPrefix actual (mixedCut middle))) ++) (afterCut edge action))
  where
    0 early : Transition (segmentState (mixedCut middle)) (mixedInserted middle)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag (mixedRootCheck middle)

    0 at : Nat
    at = transitionCount (removePairPrefix actual (mixedCut middle))

    0 afterCut : (edge : Transition (mixedInserted middle) (replayedEnd (mixedCoreRest middle))) ->
      (0 action : transitionAction edge = ORemove 5) ->
      scanRootCatalog at (nativeTrailOfChain (MoreTransitions early (MoreTransitions edge (replayedTape (mixedSuffix middle))))) =
      MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence middle)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
      scanRootCatalog (S (S at)) (replayedTrail (mixedSuffix middle))
    afterCut edge action = rewrite snd (removeRootSlots middle) in
      cong (MkRootCatalogEntry at (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::)
      (trans (catalogNativeHead edge (replayedTape (mixedSuffix middle)) (S at))
        (rewrite action in cong (scanRootCatalog (S (S at))) (sym (nativeResearchTapeExact (replayedTrail (mixedSuffix middle))))))
