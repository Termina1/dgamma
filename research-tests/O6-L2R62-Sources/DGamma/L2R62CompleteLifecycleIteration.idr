module DGamma.L2R62CompleteLifecycleIteration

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
import Data.Nat
import DGamma.L2R62ReadThreePhysicalPairs
import DGamma.L2R62ThreeNativeLifeWord
import DGamma.L2R62LifeColumnDebt
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62AttachedFixtureOrder
import DGamma.L2R62ReturnedBaseLifecycleWord
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R62NativePairExchangeDebt
import DGamma.L2R62ReturnedTargetDebtZero
import DGamma.L2R62PhasePreservingLifeStep
import DGamma.L2R62PhaseLifeIteration
import DGamma.L2R61CompleteReturnedRosterExchange
import DGamma.L2R62ReturnedAttachedIteration

%default total
%unbound_implicits off

||| Close the restricted lifecycle iteration on the exact C21 return by
||| passing that value once to the indexed reader. Neither canonical
||| release normalization nor the order-changing execution is rerun.
export
0 completeLifecycleIteration : (motion : ReturnedRosterExchange publishingReadySource **
  (PhaseLifeIteration (fst fixtureDictionaries) (snd fixtureDictionaries) attachedFixtureInversion
    (canonicalWhole publishingReadySource (exchangeActual motion))
    (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion)) (exchangeTarget motion) 1,
   lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
     (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
         (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))))) = 4,
   lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
     (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)))) = 0))
completeLifecycleIteration = close publishingReadySource returnedAttachedIteration completeReturnedRosterExchange
  where
    0 close : {0 initial, oldEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {source : Registry Nat Bool (\_ => Unit) Unit String} -> {before : List Nat} ->
      {stem : OpenBeforeSiblingReleases Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) 0 initial (MkSystemState () source)} ->
      (input : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (publishingRoot True)
        {ambient = ()} {source} {roots = [(5, publishingRoot False)]} {initial} stem before oldEnd) ->
      (read : (given : ReturnedRosterExchange input) ->
       (PhaseLifeIteration (fst fixtureDictionaries) (snd fixtureDictionaries) attachedFixtureInversion
           (canonicalWhole input (exchangeActual given))
           (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given)) (exchangeTarget given) 1,
          lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
            (appendTransitions (canonicalWhole input (exchangeActual given))
              (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
                (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))) = 4,
          lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
            (appendTransitions (canonicalWhole input (exchangeActual given))
              (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget given)))) = 0)) ->
      (returned : ReturnedRosterExchange input) ->
      (given : ReturnedRosterExchange input **
       (PhaseLifeIteration (fst fixtureDictionaries) (snd fixtureDictionaries) attachedFixtureInversion
           (canonicalWhole input (exchangeActual given))
           (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given)) (exchangeTarget given) 1,
          lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
            (appendTransitions (canonicalWhole input (exchangeActual given))
              (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
                (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))) = 4,
          lifeOrderDebt attachedFixtureInversion (nativeLifecycleOwners
            (appendTransitions (canonicalWhole input (exchangeActual given))
              (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget given)))) = 0))
    close input read returned = (returned ** read returned)
