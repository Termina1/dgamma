module DGamma.L2R67EarlierForcedRoots

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedMaximum
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32PrefixCausality
import DGamma.L2R32ProductionCut
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R3ForcedClosure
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
import DGamma.L2R67AfterBaseCatalog
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67FourKeySeed
import DGamma.L2R67KeylessReleaseScan
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67ReturnedBaseCatalog
import DGamma.L2R67SingletonRemoval
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeBaseTerminalPhase
import DGamma.L2R67WholeCatalog
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R67ZeroRootQuiet
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R7Classifier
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

||| Independent least-closure derivations for actual Root4/5/6 scanner
||| rows. Root4 is a proved seed; the later roots are forced by order,
||| without assuming that either lacks its own seed.
export
0 earlierForcedRoots : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 12,
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 13,
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 18)
earlierForcedRoots returned life positive = classify (nativeTrailOfChain (wholeAttachmentTape returned life positive))
  (cong (map catalogOrdinal) (wholeCatalog returned life positive)) (fourKeySeed returned life positive)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 classify : {a, b : St} -> {run : Transitions a b} ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (0 exact : map catalogOrdinal (scanRootCatalog 0 trail) = [0,12,13,18,24]) ->
      (0 yes : keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail 12 = True) ->
      (ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 12,
       ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 13,
       ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 18)
    classify trail exact yes = (key,
      DGamma.L2R3ForcedClosure.OrderForces key (replace {p = Elem 13} (sym exact) (There (There Here))) reflexive,
      DGamma.L2R3ForcedClosure.OrderForces key (replace {p = Elem 18} (sym exact) (There (There (There Here)))) (lteAddRight 13 {m = 5}))
      where
        0 key : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 12
        key = DGamma.L2R3ForcedClosure.KeyForces (replace {p = Elem 12} (sym exact) (There Here)) yes
