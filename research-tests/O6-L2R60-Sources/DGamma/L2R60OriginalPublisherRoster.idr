module DGamma.L2R60OriginalPublisherRoster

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

import DGamma.L2R54OriginalRootFive
import DGamma.L2R56CheckedFour

%default total
%unbound_implicits off

||| Extend the genuine original native release/root tape, in its existing
||| [5,4] lifecycle order, using the already checked route-specific
||| publishers. This does not execute or assert a reordered [4,5] life.
export
0 originalCheckedPublisherRoster :
  (final : SystemState Nat Bool (\_ => Unit) Unit String **
    roster : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,4] (publishingRootCut 2) final **
    TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) roster)))
originalCheckedPublisherRoster = case originalRootFivePublication of
  (five ** checked) => finish five (rootFourLifeAfterFive publishingOriginalRoute five) checked
  where
    0 finish : (five : PublishedRootLife 5 False (publishingRootCut 2)) ->
      (four : PublishedRootLife 4 True (pubEnd five)) ->
      (0 checked : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
        (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute)) (rootFivePublicationTape five))) ->
      (final : SystemState Nat Bool (\_ => Unit) Unit String **
        roster : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,4] (publishingRootCut 2) final **
        TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
          (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
            (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) roster)))
    finish five four checked = (pubEnd four ** LeafLifeThen 5 (pubBegan five) (pubFinished five) (publisherSingleton 4 four) **
      replace {p = TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)}
        (appendTransitionsAssociative (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute))
          (rootFivePublicationTape five)
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 four)))
        (appendComponentTotality (fst fixtureDictionaries) (snd fixtureDictionaries)
          (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace publishingOriginalRoute)) (rootFivePublicationTape five))
          (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 four)) checked (pubTotal four)))
