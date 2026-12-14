module DGamma.L2R61CompleteReturnedPublisherPlacement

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
import DGamma.L2R61ReturnedRosterExchange
import DGamma.L2R61PhasedChildAcrossFour
import DGamma.L2R61PublisherPlacements
import DGamma.L2R61ReturnedPublisherCutPlacement
import DGamma.L2R61CompleteReturnedRosterExchange

%default total
%unbound_implicits off

||| Actual earliest births and oriented lifecycle cuts on the literal
||| checked R59 return. Both use the old [5,4,3] execution.
export
0 completeReturnedPublisherPlacement : (motion : ReturnedRosterExchange publishingReadySource **
    PublisherPlacements (appendTransitions (canonicalWhole publishingReadySource (exchangeActual motion))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion)))))
completeReturnedPublisherPlacement = close publishingReadySource
  (\given => returnedPublisherCutPlacement (exchangeActual given) (exchangeFive given) (exchangeFour given) (exchangeChild given))
  completeReturnedRosterExchange
  where
    0 close : {0 initial, oldEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {source : Registry Nat Bool (\_ => Unit) Unit String} -> {before : List Nat} ->
      {stem : OpenBeforeSiblingReleases Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) 0 initial (MkSystemState () source)} ->
      (input : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (publishingRoot True)
        {ambient = ()} {source} {roots = [(5, publishingRoot False)]} {initial} stem before oldEnd) ->
      (reader : (given : ReturnedRosterExchange input) -> PublisherPlacements (appendTransitions (canonicalWhole input (exchangeActual given))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given))))) ->
      (actualReturn : ReturnedRosterExchange input) -> (given : ReturnedRosterExchange input ** PublisherPlacements (appendTransitions (canonicalWhole input (exchangeActual given))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster (exchangeFive given) (exchangeFour given) (exchangeChild given)))))
    close input reader actualReturn = (actualReturn ** reader actualReturn)
