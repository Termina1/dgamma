module DGamma.L2R68WholeFivePlacement

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Anchor
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R4OrdinalObservation
import DGamma.L2R53BaseTotal
import DGamma.L2R53CanonicalCall
import DGamma.L2R53NativePublisher
import DGamma.L2R53PrefixTotal
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54LastRoot
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFive
import DGamma.L2R54ReturnedRootFiveBase
import DGamma.L2R5RootCatalog
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ArrivalTape
import DGamma.L2R65AttachedBodyTape
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R65YieldingOwner
import DGamma.L2R66AttachReturnedEpisode
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66PublishedAttachment
import DGamma.L2R66PublishedChildRelease
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeBlockSplit
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightEarliest
import DGamma.L2R66WholeEightMember
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67ReturnedReleaseFrame
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R68ArrivalControls
import DGamma.L2R68EpisodeProductionBarrier
import DGamma.L2R68PlaceCheckedRootAtSplit
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Root5 at 13 cannot cross the preceding Root4 insertion. Its own
||| indexed checked birth determines the available and fresh cut.
export
0 wholeFivePlacement : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (occ : LocatedActionOccurrence (OInsert 5 Root (publishingRoot False)) (wholeAttachmentTape returned life positive) **
    (locatedActionOrdinal occ = 13,
     DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
       (wholeAttachmentTape returned life positive) 5 (publishingRoot False) occ,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 5 (registry (actionBeforeState occ)) = Nothing))
wholeFivePlacement returned life positive = locate (reachedEpisode frame) (reachedRoots frame) later
  (wholeAttachmentTape returned life positive)
  (trans (cong (\part => appendTransitions part later) (reachedSplit frame)) (sym (wholeOverSameBase returned life positive)))
  (reachedCut frame)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 later : Transitions (canonicalDestination publishingReadySource returned) (earlyApplicationFinal (rootEight positive))
    later = wholeAfterBase returned life positive

    0 frame : RoutedReleasePhaseFrame Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      0 4 (publishingRoot True) [(5, publishingRoot False)] (canonicalWhole publishingReadySource returned) 12
    frame = returnedReleaseFrame returned

    0 Result : {end : St} -> (run : Transitions (siblingState 0) end) -> Type
    Result run = (occ : LocatedActionOccurrence (OInsert 5 Root (publishingRoot False)) run **
      (locatedActionOrdinal occ = 13,
       DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
         run 5 (publishingRoot False) occ,
       lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 5 (registry (actionBeforeState occ)) = Nothing))

    0 locate : {cut, reached, end : St} ->
      (ep : ReleaseEpisode Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        0 (publishingRoot True) (siblingState 0) cut) ->
      (roots : RootRoute (fst fixtureDictionaries) (snd fixtureDictionaries) [(4, publishingRoot True), (5, publishingRoot False)] cut reached) ->
      (extra : Transitions reached end) -> (run : Transitions (siblingState 0) end) ->
      (0 exact : appendTransitions (appendTransitions (episodePrefixTrace ep) (rootRouteTrace roots)) extra = run) ->
      (0 count : transitionCount (episodePrefixTrace ep) = 12) -> Result run
    locate ep roots extra run exact count = onRootHead
      (\rs => appendTransitions (appendTransitions (episodePrefixTrace ep) (rootRouteTrace rs)) extra = run -> Result run)
      roots (\_, check, trailing, split => afterFour (episodePrefixTrace ep) check trailing extra run split count) exact
      where
        0 afterFour : {middle : St} -> (prior : Transitions (siblingState 0) cut) ->
          (0 produced : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (publishingRoot True))
            cut = Just (OInsertTag, middle)) ->
          (trailing : RootRoute (fst fixtureDictionaries) (snd fixtureDictionaries) [(5, publishingRoot False)] middle reached) ->
          (suffix : Transitions reached end) -> (whole : Transitions (siblingState 0) end) ->
          (0 split : appendTransitions (appendTransitions prior (MoreTransitions
            (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (publishingRoot True)) OInsertTag produced)
            (rootRouteTrace trailing))) suffix = whole) -> (0 width : transitionCount prior = 12) -> Result whole
        afterFour {middle} prior produced trailing suffix whole split width = onRootHead
          (\rs => appendTransitions (appendTransitions prior (MoreTransitions first (rootRouteTrace rs))) suffix = whole -> Result whole)
          trailing (\_, check, done, assembled => placeCheckedRootAtSplit (fst fixtureDictionaries) (snd fixtureDictionaries)
            5 (publishingRoot False) (appendTransitions prior (MoreTransitions first NoTransitions))
            (appendTransitions (rootRouteTrace done) suffix) whole check
            (trans (appendTransitionsAssociative prior (MoreTransitions first NoTransitions)
              (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (publishingRoot False))
                OInsertTag check) (appendTransitions (rootRouteTrace done) suffix)))
              (trans (sym (appendTransitionsAssociative prior (MoreTransitions first (MoreTransitions
                (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (publishingRoot False)) OInsertTag check)
                (rootRouteTrace done))) suffix)) assembled))
            (AfterProductionBarrier prior first (Right Refl)) 13
            (trans (releaseAppendCount prior (MoreTransitions first NoTransitions)) (cong (\n => n + 1) width))) split
          where
            0 first : Transition cut middle
            first = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (publishingRoot True)) OInsertTag produced
