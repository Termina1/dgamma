module DGamma.L2R67ReturnedFiveKeySeed

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R24PhysicalRelease
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R31EpisodePhases
import DGamma.L2R31QuietPrefix
import DGamma.L2R32ProductionCut
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R32RemovalCatalog
import DGamma.L2R34Native
import DGamma.L2R34PreRemoval
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R41ReleaseRoster
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Anchor
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R42RosterOrder
import DGamma.L2R42Synthesis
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
import DGamma.L2R67ReturnedBaseCatalog
import DGamma.L2R67ReturnedChildTwoRemove
import DGamma.L2R67ReturnedHeldOne
import DGamma.L2R67ReturnedReleaseWord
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

||| Root5 has its own False-release seed (as well as Root4's earlier
||| order seed). It comes from the actual checked Child2 Remove at 10.
export
0 returnedFiveKeySeed : (returned : CanonicalReleaseReturn publishingReadySource) ->
  keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (nativeTrailOfChain (canonicalWhole publishingReadySource returned)) 13 = True
returnedFiveKeySeed returned = readAtNativeRemove (canonicalWhole publishingReadySource returned)
  (replace {p = Elem (MkRootCatalogEntry 13 5 (publishingRoot False))} (sym (returnedBaseCatalog returned)) (There (There Here)))
  (returnedChildTwoRemove returned)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 accept : ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot False)
      (MkSystemState () (registry (siblingState 10))) (ORemove 2) = True
    accept = observedDeclaredChildRelease (fst fixtureDictionaries) (snd fixtureDictionaries) 0 2 (publishingRoot False)
      (MkSystemState () (registry (siblingState 10))) (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) False
      (fst (snd (snd preRemovalSiblings))) Refl Here Here

    0 readAtNativeRemove : {a, b : St} -> (run : Transitions a b) ->
      (0 row : Elem (MkRootCatalogEntry 13 5 (publishingRoot False)) (scanRootCatalog 0 (nativeTrailOfChain run))) ->
      (actual : LocatedActionOccurrence (ORemove 2) run **
        (actionBeforeState actual = MkSystemState () (registry (siblingState 10)),
         locatedActionOrdinal actual = 10, transitionTag (locatedTransition actual) = ORemoveTag)) ->
      keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain run) 13 = True
    readAtNativeRemove run row (actual ** (source, slot, _)) = seedForcedByScannedHit (fst fixtureDictionaries)
      (snd fixtureDictionaries) (nativeTrailOfChain run) (MkRootCatalogEntry 13 5 (publishingRoot False)) row 10
      (replace {p = \n => Elem n (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
          (publishingRoot False) 0 (n + 3) (nativeTrailOfChain run))} slot
        (locatedReleaseScanMember (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot False)
          (nativeTrailOfChain run) (ORemove 2) actual 2
          (trans (cong (\state => ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries)
            (publishingRoot False) state (ORemove 2)) source) accept)))
