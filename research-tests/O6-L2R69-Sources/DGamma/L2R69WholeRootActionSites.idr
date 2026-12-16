module DGamma.L2R69WholeRootActionSites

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
import DGamma.L2R30RoutedReleaseEpisode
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
import DGamma.L2R61ReturnedBaseLength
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
import DGamma.L2R66WholeEightOrdinal
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67EightPhysicalSlot
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67OwnerSixCoreWidth
import DGamma.L2R67ReturnedReleaseFrame
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R68ArrivalControls
import DGamma.L2R68EpisodeProductionBarrier
import DGamma.L2R68PlaceCheckedRootAtSplit
import DGamma.L2R68WholeFivePlacement
import DGamma.L2R68WholeFourPlacement
import DGamma.L2R68WholeSixOccurrence
import DGamma.L2R68WholeSixOrdinal
import DGamma.L2R68WholeZeroPlacement
import DGamma.L2R69NativeActionSites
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

||| Full checked root actions at the five physical positions. These
||| positions are not scanner anchors; the complete components are kept.
export
0 wholeRootActionSites : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  NativeActionSites (wholeAttachmentTape returned life positive)
    [(0, OInsert 0 Root (siblingProgram [0,1,2])), (12, OInsert 4 Root (publishingRoot True)),
     (13, OInsert 5 Root (publishingRoot False)), (18, OInsert 6 Root yieldingOwner), (24, OInsert 8 Root (publishingRoot True))]
wholeRootActionSites returned life positive = assemble (wholeAttachmentTape returned life positive)
  (wholeZeroPlacement returned life positive) (wholeFourPlacement returned life positive) (wholeFivePlacement returned life positive)
  (wholeSixOccurrence returned life positive) (wholeSixOrdinal returned life positive)
  (wholeEightOccurrence returned life positive) (eightPhysicalSlot returned life positive)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 Earliest : {end : St} -> (run : Transitions (siblingState 0) end) ->
      (actor : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
      (birth : LocatedActionOccurrence (OInsert actor Root comp) run) -> Type
    Earliest run actor comp birth = DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) run actor comp birth

    0 Fresh : {end : St} -> (run : Transitions (siblingState 0) end) ->
      (actor : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
      (birth : LocatedActionOccurrence (OInsert actor Root comp) run) -> Type
    Fresh run actor comp birth = lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} actor (registry (actionBeforeState birth)) = Nothing

    0 assemble : {end : St} -> (run : Transitions (siblingState 0) end) ->
      (zero : LocatedActionOccurrence (OInsert 0 Root (siblingProgram [0,1,2])) run **
        (locatedActionOrdinal zero = 0, Earliest run 0 (siblingProgram [0,1,2]) zero)) ->
      (four : LocatedActionOccurrence (OInsert 4 Root (publishingRoot True)) run **
        (locatedActionOrdinal four = 12, Earliest run 4 (publishingRoot True) four, Fresh run 4 (publishingRoot True) four)) ->
      (five : LocatedActionOccurrence (OInsert 5 Root (publishingRoot False)) run **
        (locatedActionOrdinal five = 13, Earliest run 5 (publishingRoot False) five, Fresh run 5 (publishingRoot False) five)) ->
      (six : LocatedActionOccurrence (OInsert 6 Root yieldingOwner) run) -> (0 atSix : locatedActionOrdinal six = 18) ->
      (eight : LocatedActionOccurrence (OInsert 8 Root (publishingRoot True)) run) -> (0 atEight : locatedActionOrdinal eight = 24) ->
      NativeActionSites run
        [(0, OInsert 0 Root (siblingProgram [0,1,2])), (12, OInsert 4 Root (publishingRoot True)),
         (13, OInsert 5 Root (publishingRoot False)), (18, OInsert 6 Root yieldingOwner), (24, OInsert 8 Root (publishingRoot True))]
    assemble run (zero ** (atZero, _)) (four ** (atFour, _, _)) (five ** (atFive, _, _)) six atSix eight atEight =
      NativeSite zero atZero (NativeSite four atFour (NativeSite five atFive (NativeSite six atSix (NativeSite eight atEight NoNativeSites))))
