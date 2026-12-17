module DGamma.L2R67EightReleaseHit

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R24PhysicalRelease
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31QuietPrefix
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
import DGamma.L2R65ArrivalTape
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R66AttachReturnedEpisode
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66PublishedAttachment
import DGamma.L2R66PublishedChildRelease
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightEarliest
import DGamma.L2R66WholeEightMember
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67ChildSevenOverlap
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67WholeChildSeven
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

||| Child7's native Remove is inside Root8's actual bounded release scan.
||| No equality of the whole scan or guesses about earlier hits are needed.
export
0 eightReleaseHit : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (slot : Nat ** (S slot = locatedActionOrdinal (wholeEightOccurrence returned life positive),
    Elem slot (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True) 0
      (locatedActionOrdinal (wholeEightOccurrence returned life positive))
      (nativeTrailOfChain (wholeAttachmentTape returned life positive)))))
eightReleaseHit returned life positive = consume
  (wholeAttachmentTape returned life positive) (locatedActionOrdinal (wholeEightOccurrence returned life positive))
  (MkSystemState (releaseWorld (released (releasedEpisode positive))) (releaseCells (released (releasedEpisode positive))))
  (MkSystemState (releaseWorld (released (releasedEpisode positive)))
    (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released (releasedEpisode positive)))))
  (childSevenOverlap (released (releasedEpisode positive))) (wholeChildSeven returned life positive)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 consume : {first, last : St} -> (run : Transitions first last) -> (ordinal : Nat) -> (source, target : St) ->
      (0 accepted : ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True)
        source (ORemove 7) = True) ->
      (removed : LocatedActionOccurrence (ORemove 7) run **
        (actionBeforeState removed = source, actionAfterState removed = target, S (locatedActionOrdinal removed) = ordinal)) ->
      (slot : Nat ** (S slot = ordinal, Elem slot
        (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True) 0 ordinal
          (nativeTrailOfChain run))))
    consume run ordinal source target accepted (removed ** (before, _, adjacent)) =
      (locatedActionOrdinal removed ** (adjacent, replace {p = \bound => Elem (locatedActionOrdinal removed)
        (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True) 0 bound
          (nativeTrailOfChain run))}
        (trans (sym (plusSuccRightSucc (locatedActionOrdinal removed) 0))
          (trans (cong S (plusZeroRightNeutral (locatedActionOrdinal removed))) adjacent))
        (locatedReleaseScanMember (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True)
          (nativeTrailOfChain run) (ORemove 7) removed 0
          (trans (cong (\state => ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries)
            (publishingRoot True) state (ORemove 7)) before) accepted))))
