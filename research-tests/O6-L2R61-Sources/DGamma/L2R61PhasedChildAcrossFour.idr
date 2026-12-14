module DGamma.L2R61PhasedChildAcrossFour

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
import DGamma.CP4RuntimeBindings
import DGamma.L2R56FourFrame
import DGamma.L2R57ChildFrame
import DGamma.L2R60PublisherLifeForeignCell
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61EmptyHostLife
import DGamma.L2R61TruePublisherHostLife
import DGamma.L2R61MoveCheckedHostLife
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R60PhaseNativeLifeMotion
import DGamma.L2R61MoveChildAcrossFour

%default total
%unbound_implicits off

||| Produce and phase the actual [5,3,4] continuation. Both all-root forced
||| families are derived on their own full tapes, with the original
||| canonical base's anchors shared. No cross-base comparison is used.
export
0 phasedChildAcrossFour : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (five : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (four : PublishedRootLife 4 True (pubEnd five)) -> (child : ChildThreeLife (pubEnd four)) ->
  (end : SystemState Nat Bool (\_ => Unit) Unit String **
    moved : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,3,4]
      (canonicalDestination publishingReadySource actual) end **
    CheckedPhasedLifeMotion (fst fixtureDictionaries) (snd fixtureDictionaries)
      (canonicalWhole publishingReadySource actual) (publisherChildLeafRoster five four child) moved)
phasedChildAcrossFour actual five four child = case moveChildAcrossFour actual five four child of
  (end ** (moved, exact)) => (end ** moved ** phaseNativeLifeMotion publishingReadySource actual
    (publisherChildLeafRoster five four child) moved exact)
