module DGamma.L2R60RoutedPublisherReads

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R59RoutedPublisherIterator
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60RootFiveActualStage

%default total
%unbound_implicits off

||| Read both actual publisher stages on the very same native returned
||| chain. The supplied route is the normalizer's result, not a rebuilt route.
export
0 returnedPublisherReads : {0 initial, oldEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {source : Registry Nat Bool (\_ => Unit) Unit String} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) 0 initial (MkSystemState () source)} ->
  (input : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (publishingRoot True)
    {ambient = ()} {source} {roots = [(5, publishingRoot False)]} {initial} stem before oldEnd) ->
  (actual : CanonicalReleaseReturn input) ->
  (five : PublishedRootLife 5 False (canonicalDestination input actual)) ->
  (four : PublishedRootLife 4 True (pubEnd five)) ->
  (child : ChildThreeLife (pubEnd four)) ->
  (PublisherStageRead (appendTransitions (canonicalWhole input actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))) 5 False,
   PublisherStageRead (appendTransitions (canonicalWhole input actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))) 4 True)
returnedPublisherReads {stem} input (anchor ** actual) five four child =
  case routedRootFiveIterator (ownerRosterTape stem) (reorderedRoute (nativeReturn actual)) five four child of
    (stage5 ** reads5) =>
      case routedRootFourIterator (ownerRosterTape stem) (reorderedRoute (nativeReturn actual)) five four child of
        (stage4 ** reads4) => (MkPublisherStageRead stage5 reads5, MkPublisherStageRead stage4 reads4)
