module DGamma.L2R62ReturnedExchangeTargetTotal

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

%default total
%unbound_implicits off

||| Certify the EXACT returned exchange target. Its literal canonical
||| base already occurs in the source certificate and is not replayed.
||| The target extension is certified edge by edge at its own cuts.
export
0 returnedExchangeTargetTotal : (motion : ReturnedRosterExchange publishingReadySource) ->
  TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))
returnedExchangeTargetTotal motion = appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
  (canonicalWhole publishingReadySource (exchangeActual motion))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))
  (fst (totalAppendSplit (canonicalWhole publishingReadySource (exchangeActual motion))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
      (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion)))
    (exchangeSourceTotal motion)))
  (movedPhysicalTotal (exchangeFive motion) childAtFive (fourAtFive (exchangeActual motion) (exchangeFive motion))
    (readThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))
  where
    0 apart : Not (the Nat 3 = 4)
    apart Refl impossible

    0 childAtFive : lookupFiber @{fst fixtureDictionaries} 3 (registry (pubEnd (exchangeFive motion))) =
      Just (freshFiber (siblingProgram []) (ChildOf 0))
    childAtFive = trans (sym (publisherLifeForeignCell 3 apart (exchangeFour motion)))
      (childFreshAfterPublishers (exchangeActual motion) (exchangeFive motion) (exchangeFour motion))

    0 fourAtFive : (actual : CanonicalReleaseReturn publishingReadySource) ->
      (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
      lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd life)) = Just (freshFiber (publishingRoot True) Root)
    fourAtFive (anchor ** native) life = snd (rootFourAcrossFive (reorderedRoute (nativeReturn native)) life)
