module DGamma.L2R60CompleteReturnedPhasedReplay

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

import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R60ReexecuteReturnedRoster
import DGamma.L2R60PhysicalLifeCut
import DGamma.L2R60PrependPhysicalLifeCut
import DGamma.L2R60ThirdPhysicalLifeCut

%default total
%unbound_implicits off

||| Close the same-order native re-execution on C22's real returned [5,4,3]
||| roster. Both full forced-phase families, literal external inputs and
||| actual Child3 physical cuts are tied to the exact original/replayed
||| tapes. Keep the original normalization witness and CP3 totality.
export
0 completeReturnedPhasedReplay :
  (actual : CanonicalReleaseReturn publishingReadySource **
   five : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual) **
   four : PublishedRootLife 4 True (pubEnd five) **
   child : ChildThreeLife (pubEnd four) **
   end : SystemState Nat Bool (\_ => Unit) Unit String **
   replayed : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,4,3] (canonicalDestination publishingReadySource actual) end **
    (normalizeCanonicalRelease publishingReadySource = Just actual,
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (canonicalWhole publishingReadySource actual)
         (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))),
     CheckedPhasedLifeMotion (fst fixtureDictionaries) (snd fixtureDictionaries) (canonicalWhole publishingReadySource actual)
       (publisherChildLeafRoster five four child) replayed,
     PhysicalLifeCut (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (appendTransitions (canonicalWhole publishingReadySource actual)
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))),
     PhysicalLifeCut (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (appendTransitions (canonicalWhole publishingReadySource actual)
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) replayed))))
completeReturnedPhasedReplay = onPacket publishingReadySource completeReturnedPublisherRoster
  where
    0 onPacket : {0 initial, oldEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {source : Registry Nat Bool (\_ => Unit) Unit String} -> {before : List Nat} ->
      {stem : OpenBeforeSiblingReleases Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) 0 initial (MkSystemState () source)} ->
      (input : ReadyReleaseSource (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (publishingRoot True)
        {ambient = ()} {source} {roots = [(5, publishingRoot False)]} {initial} stem before oldEnd) ->
      (actual : CanonicalReleaseReturn input **
         five : PublishedRootLife 5 False (canonicalDestination input actual) **
         four : PublishedRootLife 4 True (pubEnd five) **
         child : ChildThreeLife (pubEnd four) **
          (normalizeCanonicalRelease input = Just actual,
           TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
             (appendTransitions (canonicalWhole input actual)
               (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))))) ->
      (actual : CanonicalReleaseReturn input **
         five : PublishedRootLife 5 False (canonicalDestination input actual) **
         four : PublishedRootLife 4 True (pubEnd five) **
         child : ChildThreeLife (pubEnd four) **
         end : SystemState Nat Bool (\_ => Unit) Unit String **
         replayed : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,4,3] (canonicalDestination input actual) end **
          (normalizeCanonicalRelease input = Just actual,
           TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
             (appendTransitions (canonicalWhole input actual)
               (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))),
           CheckedPhasedLifeMotion (fst fixtureDictionaries) (snd fixtureDictionaries) (canonicalWhole input actual)
             (publisherChildLeafRoster five four child) replayed,
           PhysicalLifeCut (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (appendTransitions (canonicalWhole input actual)
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))),
           PhysicalLifeCut (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (appendTransitions (canonicalWhole input actual)
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) replayed))))
    onPacket input (actual ** five ** four ** child ** (called, checked)) =
      case reexecuteReturnedRoster input actual (publisherChildLeafRoster five four child) of
        (end ** replayed ** phased) => (actual ** five ** four ** child ** end ** replayed ** (called, checked, phased,
          prependPhysicalLifeCut (canonicalWhole input actual)
            (DPair.fst (thirdLifeCutAtFour (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))),
          prependPhysicalLifeCut (canonicalWhole input actual)
            (DPair.fst (thirdLifeCutAtFour (fst fixtureDictionaries) (snd fixtureDictionaries) replayed))))
