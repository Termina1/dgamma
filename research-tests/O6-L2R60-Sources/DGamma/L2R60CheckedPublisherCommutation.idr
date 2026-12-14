module DGamma.L2R60CheckedPublisherCommutation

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

import DGamma.Core
import DGamma.Unified
import DGamma.L2R60CheckedPublisherReads
import DGamma.L2R60PublisherPairComposition

%default total
%unbound_implicits off

||| Apply the admitted-composition theorem to the literal C22-returned
||| publisher stages, keeping the actual call witness and CP3 totality.
||| Both arbitrary captured inverses participate in the ordered compositions.
export
0 checkedReturnedPublisherCommutation :
  (actual : CanonicalReleaseReturn publishingReadySource **
   five : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual) **
   four : PublishedRootLife 4 True (pubEnd five) **
   child : ChildThreeLife (pubEnd four) **
   readsFive : PublisherStageRead (appendTransitions (canonicalWhole publishingReadySource actual)
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))) 5 False **
   readsFour : PublisherStageRead (appendTransitions (canonicalWhole publishingReadySource actual)
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))) 4 True **
    (normalizeCanonicalRelease publishingReadySource = Just actual,
     TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (appendTransitions (canonicalWhole publishingReadySource actual)
         (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))),
     (capture5, capture4 : EffectState Nat Bool (\_ => Unit) Unit) ->
       PartialCommute (EffectStateEquivalence (snd fixtureDictionaries))
        (runTraceEffectTransformation (TraceCompose
          (TraceGenerator (IteratorYieldedGenerator (publisherStage readsFive) capture5))
          (TraceGenerator (IteratorForwardGenerator (publisherStage readsFive)))))
        (runTraceEffectTransformation (TraceCompose
          (TraceGenerator (IteratorYieldedGenerator (publisherStage readsFour) capture4))
          (TraceGenerator (IteratorForwardGenerator (publisherStage readsFour)))))))
checkedReturnedPublisherCommutation = onPacket publishingReadySource checkedReturnedPublisherReads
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
               (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))),
           PublisherStageRead (appendTransitions (canonicalWhole input actual)
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))) 5 False,
           PublisherStageRead (appendTransitions (canonicalWhole input actual)
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))) 4 True)) ->
      (actual : CanonicalReleaseReturn input **
         five : PublishedRootLife 5 False (canonicalDestination input actual) **
         four : PublishedRootLife 4 True (pubEnd five) **
         child : ChildThreeLife (pubEnd four) **
         readsFive : PublisherStageRead (appendTransitions (canonicalWhole input actual)
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))) 5 False **
         readsFour : PublisherStageRead (appendTransitions (canonicalWhole input actual)
             (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))) 4 True **
          (normalizeCanonicalRelease input = Just actual,
           TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
             (appendTransitions (canonicalWhole input actual)
               (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))),
           (capture5, capture4 : EffectState Nat Bool (\_ => Unit) Unit) ->
             PartialCommute (EffectStateEquivalence (snd fixtureDictionaries))
              (runTraceEffectTransformation (TraceCompose
                (TraceGenerator (IteratorYieldedGenerator (publisherStage readsFive) capture5))
                (TraceGenerator (IteratorForwardGenerator (publisherStage readsFive)))))
              (runTraceEffectTransformation (TraceCompose
                (TraceGenerator (IteratorYieldedGenerator (publisherStage readsFour) capture4))
                (TraceGenerator (IteratorForwardGenerator (publisherStage readsFour)))))))
    onPacket input (actual ** five ** four ** child ** (called, checked, readsFive, readsFour)) =
      (actual ** five ** four ** child ** readsFive ** readsFour **
        (called, checked, publisherPairComposition readsFive readsFour))
