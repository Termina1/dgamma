module DGamma.L2R62ReturnedPairedPublisherShapes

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

%default total
%unbound_implicits off

||| Specialize the four shared-payload rule shapes on the two actual
||| continuations of a returned exchange. Both six-edge reads belong to
||| the exact tapes in the exchange's all-entry phase observation.
export
0 returnedPairedPublisherShapes : (motion : ReturnedRosterExchange publishingReadySource) ->
  (old : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 4 3
     (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
       (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion))) **
   new : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4
     (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion)) **
   host : OwnedHostLife {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
     (fst fixtureDictionaries) (snd fixtureDictionaries) 4 () **
    (ReachedHostShapes host (firstFinish old) (secondOpen old) (secondFinish old),
     ReachedHostShapes host (secondFinish new) (thirdOpen new) (exchangeEnd motion),
     lookupBinding {key = Bool} {value = \_ => Unit} @{snd fixtureDictionaries} True (ownedValues (fiberTable (hostDone host))) = Just ()))
returnedPairedPublisherShapes motion = pack (exchangeFive motion)
  (fourAtFive (exchangeActual motion) (exchangeFive motion))
  (readThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries)
    (publisherChildLeafRoster (exchangeFive motion) (exchangeFour motion) (exchangeChild motion)))
  (readThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) (exchangeTarget motion))
  where
    0 fourAtFive : (actual : CanonicalReleaseReturn publishingReadySource) ->
      (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
      lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd life)) = Just (freshFiber (publishingRoot True) Root)
    fourAtFive (anchor ** native) life = snd (rootFourAcrossFive (reorderedRoute (nativeReturn native)) life)

    0 pack : {0 start, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {0 source : Transitions start oldEnd} -> {0 target : Transitions start newEnd} ->
      (five : PublishedRootLife 5 False start) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd five)) = Just (freshFiber (publishingRoot True) Root)) ->
      ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 4 3 source ->
      ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4 target ->
      (old : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 4 3 source **
       new : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4 target **
       host : OwnedHostLife {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
         (fst fixtureDictionaries) (snd fixtureDictionaries) 4 () **
        (ReachedHostShapes host (firstFinish old) (secondOpen old) (secondFinish old),
         ReachedHostShapes host (secondFinish new) (thirdOpen new) newEnd,
         lookupBinding {key = Bool} {value = \_ => Unit} @{snd fixtureDictionaries} True (ownedValues (fiberTable (hostDone host))) = Just ()))
    pack five found old new = (old ** new ** pairedPublisherShapes five found old new)
