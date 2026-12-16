module DGamma.L2R110CertifyWholeScans

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R72ExactRootCatalogEntry
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeRequests
import DGamma.L2R77RankedNativeLex
import DGamma.L2R82PassageEarlierDistances
import DGamma.L2R82RankFromCatalogSplice
import DGamma.L2R101ForcedGapFive
import DGamma.L2R101RelocatedPhaseScan
import DGamma.L2R101SelectedCoordinates
import DGamma.L2R108ReachedCore
import DGamma.L2R109CatalogRequests
import DGamma.L2R109EarlyRootSite
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109SelectedCatalogRank
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CatalogOnNative
import DGamma.L2R110ForcedAtAcceptedAnchor
import DGamma.L2R110RankedWholeScans
import DGamma.L2R110ScannerCatalogSections

%default total
%unbound_implicits off

||| Rebuild scanner acceptance and the lex decrease on the two actual
||| whole tapes. The selected distance is not tested or assumed on output.
export
0 certifyWholeScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (orig : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  (0 oldQuiet : QuietExtension ne ke (cutPrefix cut) tape) ->
  (0 newQuiet : QuietExtension ne ke (cutPrefix cut) (wholeTape run)) ->
  (0 forced : ForcedOnTrace ne ke (researchTrail orig) (k + 5)) ->
  (0 phase : phaseScanOk ne ke (researchTrail orig) = True) ->
  RankedWholeScans ne ke (nativeTrailOfChain (cutPrefix cut)) (researchTrail orig)
    (researchTrail (wholeAvailability run)) root moving k
certifyWholeScans {name} {key} {world} {error} {value} ne ke {a} {z} {tape} {root} {moving} birth {k} cut run orig oldQuiet newQuiet forced phase =
  case scannerCatalogSections birth cut run orig of
    (oldSplit, newSplit) => establish oldSplit newSplit
  where
    0 base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (cutPrefix cut)
    base = nativeTrailOfChain (cutPrefix cut)

    0 left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tape
    left = researchTrail orig

    0 right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (wholeTape run)
    right = researchTrail (wholeAvailability run)

    0 front : List (RootCatalogEntry name key world error value)
    front = scanRootCatalog 0 base

    0 later : List (RootCatalogEntry name key world error value)
    later = catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth))

    0 earlier : (row : RootCatalogEntry name key world error value) -> (0 member : Elem row front) ->
      rootDistance ne ke left (catalogOrdinal row) = rootDistance ne ke right (catalogOrdinal row)
    earlier = passageEarlierDistances oldQuiet newQuiet base left right

    0 establish :
      (0 oldSplit : scanRootCatalog 0 left = front ++ MkRootCatalogEntry (transitionCount (cutPrefix cut) + 5) root moving :: later) ->
      (0 newSplit : scanRootCatalog 0 right = front ++ MkRootCatalogEntry (transitionCount (cutPrefix cut)) root moving :: later) ->
      RankedWholeScans ne ke base left right root moving k
    establish oldSplit newSplit =
      case forcedGapFive ne ke root moving base left right oldQuiet newQuiet later oldSplit newSplit
          (replace {p = \n => ForcedOnTrace ne ke left (n + 5)} (sym (cutCount cut)) forced) of
        (anchor ** (oldAnchor, newAnchor, strict, gap)) =>
          ScansRanked oldAtRank newAtRank anchor
            (replace {p = \n => anchorOf ne ke left (n + 5) = Just anchor} (cutCount cut) oldAnchor)
            (replace {p = \n => anchorOf ne ke right n = Just anchor} (cutCount cut) newAnchor)
            (replace {p = \n => targetPosition ne ke left (n + 5) = targetPosition ne ke right n} (cutCount cut)
              (snd (selectedCoordinates ne ke root moving base left right oldQuiet newQuiet later oldSplit newSplit)))
            forced (atReachedAnchor anchor newAnchor) phase reachedAccepts earlier
            (replace {p = \n => rootDistance ne ke left (n + 5) = rootDistance ne ke right n + 5} (cutCount cut) gap)
            (rankFromCatalogSplice ne ke left right front later root moving (transitionCount (cutPrefix cut) + 5)
              (transitionCount (cutPrefix cut)) oldSplit newSplit earlier strict)
      where
        0 prefixRank : length (catalogRequests 0 (nativeRequests (cutPrefix cut))) = length front
        prefixRank = cong length (sym (catalogOnNative (cutPrefix cut) 0))

        0 oldAtRank : head' (drop (length front) (scanRootCatalog 0 left)) = Just (MkRootCatalogEntry (k + 5) root moving)
        oldAtRank = replace {p = \rank => head' (drop rank (scanRootCatalog 0 left)) = Just (MkRootCatalogEntry (k + 5) root moving)}
          prefixRank (fst (selectedCatalogRank birth cut run orig))

        0 newAtRank : head' (drop (length front) (scanRootCatalog 0 right)) = Just (MkRootCatalogEntry k root moving)
        newAtRank = replace {p = \rank => head' (drop rank (scanRootCatalog 0 right)) = Just (MkRootCatalogEntry k root moving)}
          prefixRank (snd (selectedCatalogRank birth cut run orig))

        0 reachedAccepts : phaseScanOk ne ke right = True
        reachedAccepts = relocatedPhaseScan ne ke root moving base left right oldQuiet newQuiet later oldSplit newSplit phase

        0 atReachedAnchor : (anchor : Nat) -> (0 read : anchorOf ne ke right (transitionCount (cutPrefix cut)) = Just anchor) ->
          ForcedOnTrace ne ke right k
        atReachedAnchor anchor read = case earlyRootSite birth cut run of
          (site ** ordinal) => forcedAtAcceptedAnchor ne ke right (MkRootCatalogEntry k root moving) anchor
            (replace {p = \n => anchorOf ne ke right n = Just anchor} (cutCount cut) read)
            (exactRootCatalogEntry right root moving k site ordinal) reachedAccepts
