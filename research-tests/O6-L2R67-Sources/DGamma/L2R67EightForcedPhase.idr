module DGamma.L2R67EightForcedPhase

import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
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
import DGamma.L2R27ReleaseMaximum
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31EpisodePhases
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R3Attached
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
import DGamma.L2R66WholeBlockSplit
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightEarliest
import DGamma.L2R66WholeEightMember
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightOrdinal
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67ChildSevenOverlap
import DGamma.L2R67CoreSevenRelease
import DGamma.L2R67EightAnchor
import DGamma.L2R67EightCatalogRow
import DGamma.L2R67EightCoreCut
import DGamma.L2R67EightPhaseSplit
import DGamma.L2R67EightReleaseHit
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67OwnerSixCoreFinish
import DGamma.L2R67OwnerSixCoreWidth
import DGamma.L2R67OwnerSixExtended
import DGamma.L2R67WholeChildSeven
import DGamma.L2R6Anchors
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

||| Root8's L2R6 phase on the authentic whole native tape: reached Begin
||| cut, actual Finish before the licensed final Remove, and exact anchor.
export
0 eightForcedPhase : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (nativeTrailOfChain (wholeAttachmentTape returned life positive))
    (MkRootCatalogEntry (locatedActionOrdinal (wholeEightOccurrence returned life positive)) 8 (publishingRoot True))
eightForcedPhase returned life positive = assemble
  (openedSixPrefix returned life episode) core (rootEightTape (rootEight positive))
  (wholeAttachmentTape returned life positive) (locatedActionOrdinal (wholeEightOccurrence returned life positive))
  (eightPhaseSplit returned life positive) (eightCoreCut returned life positive)
  (eightCatalogRow returned life positive) (eightAnchor returned life positive)
  (ownerSixExtended episode) (coreSevenRelease episode) (ownerSixCoreWidth episode) (ownerSixCoreFinish episode)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive

    0 core : Transitions (earlyApplicationFinal (opening episode))
      (the St (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))))
    core = appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))

    0 assemble : {first, opened, removed, last : St} -> (prior : Transitions first opened) ->
      (body : Transitions opened removed) -> (tail : Transitions removed last) ->
      (run : Transitions first last) -> (ordinal : Nat) ->
      (0 split : appendTransitions prior (appendTransitions body tail) = run) ->
      (0 extent : transitionCount prior + transitionCount body = ordinal) ->
      (0 member : Elem (MkRootCatalogEntry ordinal 8 (publishingRoot True)) (scanRootCatalog 0 (nativeTrailOfChain run))) ->
      (0 scans : (keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain run) ordinal = True,
        anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain run) ordinal = Just ordinal,
        ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain run) ordinal)) ->
      (0 grammar : ActorLifecycleOnlyExtended (fst fixtureDictionaries) 6 body) ->
      (release : DGamma.L2R3Attached.AttachedRelease Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 6 body (publishingRoot True) **
        transitionCount body = S (locatedActionOrdinal (DGamma.L2R3Attached.AttachedRelease.releaseOccurrence release))) ->
      (0 width : transitionCount body = 4) ->
      (finalLife : LocatedActionOccurrence (LAdvance 6) body **
        (locatedActionOrdinal finalLife = 1, transitionTag (locatedTransition finalLife) = LFinishTag)) ->
      ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        (nativeTrailOfChain run) (MkRootCatalogEntry ordinal 8 (publishingRoot True))
    assemble {opened} {removed} prior body tail run ordinal split extent member (key, anchor, _) grammar (release ** terminal) width
      (finalLife ** (lifeAtOne, _)) =
      MkForcedRootPhase (MkRootCatalogEntry ordinal 8 (publishingRoot True)) member reflexive key
        6 opened removed prior body tail grammar split release (LAdvance 6) finalLife True Refl Refl Refl
        (replace {p = \n => LT n (locatedActionOrdinal (DGamma.L2R3Attached.AttachedRelease.releaseOccurrence release))}
          (sym lifeAtOne) (replace {p = LT 1} (sym (cong pred (trans (sym terminal) width))) (LTESucc (LTESucc LTEZero))))
        terminal (trans anchor (cong Just (trans (sym extent) (cong (transitionCount prior +) terminal))))
        (replace {p = \n => LTE n ordinal} (sym extent) reflexive)
