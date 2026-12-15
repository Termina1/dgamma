module DGamma.L2R62ReturnedPhaseTransport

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
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R62NativeLifecycleOwnersAppend
import DGamma.L2R62RouteLifecycleOwnersEmpty
import DGamma.L2R62ReadThreePhysicalPairs
import DGamma.L2R62ThreeNativeLifeWord
import DGamma.L2R62LifeColumnDebt
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62AttachedFixtureOrder
import DGamma.L2R62ReturnedBaseLifecycleWord
import DGamma.L2R62NativePairExchangeDebt
import DGamma.L2R62ReturnedTargetDebtZero
import DGamma.L2R62PhasePreservingLifeStep
import DGamma.L2R62PhaseLifeIteration
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R62LeafRootEntryMembership
import DGamma.L2R62TransportAllForcedPhases

%default total
%unbound_implicits off

||| On the real order-changing return, carry any catalog member through
||| the common base to its own reached phase with the same anchor. Both
||| force directions are available; no equality of entire catalogs or
||| of phase records is assumed or asserted.
export
0 returnedPhaseTransport : (motion : ReturnedRosterExchange publishingReadySource) ->
  (entry : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
  (0 beforeMember : Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions
    (canonicalWhole publishingReadySource (exchangeActual motion))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
      (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))))))) ->
  (Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))))),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
         (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))))) (catalogOrdinal entry) ->
     ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))) (catalogOrdinal entry),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))) (catalogOrdinal entry) ->
     ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
         (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))))) (catalogOrdinal entry),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
         (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))))) (catalogOrdinal entry) ->
     ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))) entry,
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))) (catalogOrdinal entry) ->
     ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
         (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))))) entry,
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
         (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))))) (catalogOrdinal entry) =
     anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))) (catalogOrdinal entry))
returnedPhaseTransport motion = onInput publishingReadySource motion
  where
    0 onInput : {0 initial, oldEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {source : Registry Nat Bool (\_ => Unit) Unit String} -> {before : List Nat} ->
      {stem : OpenBeforeSiblingReleases Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) 0 initial (MkSystemState () source)} ->
      (input : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (publishingRoot True)
        {ambient = ()} {source} {roots = [(5, publishingRoot False)]} {initial} stem before oldEnd) ->
      (given : ReturnedRosterExchange input) ->
      (entry : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
      (0 beforeMember : Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions
        (canonicalWhole input (exchangeActual given))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
          (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))))) ->
      (Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget given))))),
       ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
             (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))) (catalogOrdinal entry) ->
         ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget given)))) (catalogOrdinal entry),
       ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget given)))) (catalogOrdinal entry) ->
         ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
             (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))) (catalogOrdinal entry),
       ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
             (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))) (catalogOrdinal entry) ->
         ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget given)))) entry,
       ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget given)))) (catalogOrdinal entry) ->
         ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
             (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))) entry,
       anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
             (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))) (catalogOrdinal entry) =
         anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain (appendTransitions (canonicalWhole input (exchangeActual given))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget given)))) (catalogOrdinal entry))
    onInput input given entry beforeMember = transportAllForcedPhases (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True)
      (canonicalWhole input (exchangeActual given))
      (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given)) (exchangeTarget given)
      (exchangeObservation given) entry beforeMember
