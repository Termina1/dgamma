module DGamma.L2R60ReturnedPreRootPhysicalCut

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase

import Data.Fin
import Data.List.Elem
import Data.Maybe
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R44SourceChoice
import DGamma.L2R53Publisher
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53PrefixTotal
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source

import DGamma.L2R35LeafSuffix
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention

import DGamma.L2R56ReturnedPublishers
import DGamma.L2R57ChildLife
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R58PublisherChildTape

import DGamma.L2R59CompleteReturnedRoster
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60RoutedPublisherReads

import DGamma.L2R60WholeReleasePrefixCut

import DGamma.L2R34Release
import DGamma.L2R53ReplaceRootSuffix

%default total
%unbound_implicits off

||| The actual returned publisher base has a physical pre-root cut after
||| twelve edges: its ten checked stem transitions followed by the two
||| real reordered Remove transitions. No root-to-Begin timing or
||| RoutedReleasePhaseFrame is asserted.
export
0 returnedPreRootPhysicalCut : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (cut : SystemState Nat Bool (\_ => Unit) Unit String **
    prior : Transitions (siblingState 0) cut **
    arrivals : RootRoute (fst fixtureDictionaries) (snd fixtureDictionaries)
      [(4, publishingRoot True), (5, publishingRoot False)] cut (canonicalDestination publishingReadySource actual) **
    (canonicalWhole publishingReadySource actual = appendTransitions prior (rootRouteTrace arrivals),
     transitionCount prior = 12))
returnedPreRootPhysicalCut (anchor ** actual) = case wholeReleasePrefixCut
  (ownerRosterTape siblingParentStem) (reorderedRoute (nativeReturn actual)) of
    (cut ** prior ** arrivals ** (whole, count)) => (cut ** prior ** arrivals ** (whole, trans count physicalCount))
  where
    0 stemCount : transitionCount (ownerRosterTape siblingParentStem) = 10
    stemCount = trans (cong transitionCount parentStemAsPrefix) Refl

    0 physicalCount : transitionCount (ownerRosterTape siblingParentStem) +
      length (rankedActors (rankedPeers (computedWord actual)) ++ [anchor]) = 12
    physicalCount = trans (cong (\count => count + length (rankedActors (rankedPeers (computedWord actual)) ++ [anchor])) stemCount)
      (cong (10 +) (sym (releaseOrderLength (anchoredReleaseScript anchor (computedWord actual)))))
