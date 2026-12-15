module DGamma.L2R80SameYieldPrefixRank

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R26WordBirth
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R77CatalogAcrossCut
import DGamma.L2R77CatalogNativeHead
import DGamma.L2R77PrefixCatalogExact
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79OneCutChildInsert

%default total
%unbound_implicits off

||| At the preceding Begin leg the retained prefix includes the actual
||| Child Insert. Its catalog is the same as the fifth leg's pre-core
||| prefix catalog, so the two physical cuts select the same rank.
export
0 sameYieldPrefixRank :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (one : MixedPacketCut actual FZ) ->
  scanRootCatalog 0 (beginPrefixTrail actual one) = scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))
sameYieldPrefixRank actual one = case oneCutChildInsert actual one of
  (child ** (exact, label, _)) => trans
    (catalogAcrossCut (fst fixtureDictionaries) (snd fixtureDictionaries) (passageComponent (reachedPassage actual))
      (passagePrefix (reachedPassage actual)) (MoreTransitions child NoTransitions) (beginPrefixTrail actual one)
      (cong (appendTransitions (passagePrefix (reachedPassage actual))) (sym exact)))
    (trans (cong (scanRootCatalog 0 (nativeTrailOfChain (passagePrefix (reachedPassage actual))) ++) (silent child label))
      (trans (appendNilRightNeutral (scanRootCatalog 0 (nativeTrailOfChain (passagePrefix (reachedPassage actual)))))
        (sym (prefixCatalogExact (passagePrefixTrail (reachedPassage actual))))))
  where
    0 silent : (child : Transition (oldFamily actual 0) (segmentState one)) ->
      (0 label : transitionAction child = OInsert 5 (ChildOf 2) (smallComponent False)) ->
      scanRootCatalog (transitionCount (passagePrefix (reachedPassage actual)))
        (nativeTrailOfChain (MoreTransitions child NoTransitions)) = []
    silent child label = trans (catalogNativeHead child NoTransitions (transitionCount (passagePrefix (reachedPassage actual))))
      (rewrite label in Refl)
