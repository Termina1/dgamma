module DGamma.L2R68WholeSixScanFalse

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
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
import DGamma.L2R64FalseObserver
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
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R68ArrivalControls
import DGamma.L2R68AttachmentSeedScan
import DGamma.L2R68ChainWordCount
import DGamma.L2R68ThroughSegment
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

||| On the real tape at 18, Root5's publication resets any prior seed.
||| The two Root4 controls and keyless Root6 cannot establish a new one.
export
0 wholeSixScanFalse : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  foldl attachmentSeedStep False (take 19 (chainWord (wholeAttachmentTape returned life positive))) = False
wholeSixScanFalse returned life positive = trans (cong scan (sym whole))
  (trans (cong (\n => foldl attachmentSeedStep False (take (S (n + 4)) (prior ++ (segment ++ later)))) (sym width))
    (throughSegment attachmentSeedStep False prior segment later 4
      (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    Act : Type
    Act = Action Nat Bool (\_ => Unit) Unit String

    0 scan : List Act -> Bool
    scan = foldl attachmentSeedStep False . take 19

    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive

    0 base : Transitions (siblingState 0) (canonicalDestination publishingReadySource returned)
    base = canonicalWhole publishingReadySource returned

    0 localTape : Transitions (canonicalDestination publishingReadySource returned) (ownerBorn (arrival episode))
    localTape = appendTransitions (rootFivePublicationTape life) (arrivalTape (arrival episode))

    0 tailTape : Transitions (ownerBorn (arrival episode)) (earlyApplicationFinal (rootEight positive))
    tailTape = appendTransitions (freshRootHistory episode) (rootEightTape (rootEight positive))

    0 prior, segment, later : List Act
    prior = chainWord base
    segment = [LBegin 5, LAdvance 5, ORetire 4, ORemove 4, OInsert 6 Root yieldingOwner]
    later = chainWord tailTape

    0 width : length prior = 14
    width = trans (chainWordCount base) (returnedBaseLength returned)

    0 whole : prior ++ (segment ++ later) = chainWord (wholeAttachmentTape returned life positive)
    whole = trans (cong (prior ++) (sym (chainWordAppend localTape tailTape)))
      (trans (sym (chainWordAppend base (appendTransitions localTape tailTape)))
        (trans (cong (\run => chainWord (appendTransitions base run))
            (appendTransitionsAssociative (rootFivePublicationTape life) (arrivalTape (arrival episode)) tailTape))
          (cong chainWord (sym (wholeOverSameBase returned life positive)))))
