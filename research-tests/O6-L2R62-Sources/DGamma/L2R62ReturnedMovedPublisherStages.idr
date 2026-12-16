module DGamma.L2R62ReturnedMovedPublisherStages

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionPremiseSplit
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R56FourFrame
import DGamma.L2R57ChildLife
import DGamma.L2R57ChildFrame
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R60PublisherLifeForeignCell
import DGamma.L2R61ReturnedRosterExchange
import DGamma.L2R62ReadThreePhysicalPairs
import DGamma.L2R62MovedPhysicalTotal
import DGamma.L2R39ParentStem
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import Data.List.Elem
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R44SourceChoice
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
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildTape
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60RoutedPublisherReads
import DGamma.L2R60WholeReleasePrefixCut
import DGamma.L2R34Release
import DGamma.L2R53ReplaceRootSuffix
import DGamma.CP4RuntimeBindings
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R61OwnedHostLife
import DGamma.L2R62ThreePhysicalPairs
import DGamma.L2R62ReachedHostShapes
import DGamma.L2R62PairedPublisherShapes
import DGamma.L2R60OpenedFiveOnRoster
import DGamma.L2R60PublisherOpenedPayload
import DGamma.L2R60PublisherStageRead
import DGamma.L2R62MovedPublisherStageReads

%default total
%unbound_implicits off

||| The two publisher descriptors and the negative predecessor read are
||| tied to the exact moved target of the exchange, not the old roster.
export
0 returnedMovedPublisherStages : (motion : ReturnedRosterExchange publishingReadySource) ->
  (cuts : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)) **
    (PublisherStageRead (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))) 5 False,
     PublisherStageRead (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))) 4 True,
     checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4) (secondFinish cuts) = Nothing))
returnedMovedPublisherStages motion = readOnReturn (exchangeActual motion) (exchangeFive motion)
  (readThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))
  where
    0 readOnReturn : (actual : CanonicalReleaseReturn publishingReadySource) ->
      {0 end : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {0 tail : Transitions (canonicalDestination publishingReadySource actual) end} ->
      (five : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
      ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4 tail ->
      (cuts : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4 tail **
        (PublisherStageRead (appendTransitions (canonicalWhole publishingReadySource actual) tail) 5 False,
         PublisherStageRead (appendTransitions (canonicalWhole publishingReadySource actual) tail) 4 True,
         checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4) (secondFinish cuts) = Nothing))
    readOnReturn (anchor ** native) five cuts = (cuts **
      movedPublisherStageReads (canonicalWhole publishingReadySource (anchor ** native)) five
        (openedFiveRowOnRoster (reorderedRoute (nativeReturn native)) five)
        (snd (rootFourAcrossFive (reorderedRoute (nativeReturn native)) five)) cuts)
