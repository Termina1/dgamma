module DGamma.L2R62ReturnedAllParentStages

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
import DGamma.L2R61AppendRegisteredStage
import DGamma.L2R61LiftRegisteredReturnStage
import DGamma.L2R61ReachedParentSlots
import DGamma.L2R61ParentSecondActualStage
import DGamma.L2R61ParentFinalActualStage
import DGamma.L2R60ParentContinuationStages
import DGamma.L2R61ReturnedParentSlots

%default total
%unbound_implicits off

||| Retain the three independently installed native Parent0 descriptors
||| (slot 3 with SuffixHere, slot 5, slot 7) on the same returned tape.
||| The two later stages are not emulated as continuations at slot 3.
export
0 returnedAllParentStages : (actual : CanonicalReleaseReturn publishingReadySource) ->
  {last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (future : Transitions (canonicalDestination publishingReadySource actual) last) ->
  (first : IteratorStage Nat Bool Unit String (\_ => Unit) 0 (appendTransitions (canonicalWhole publishingReadySource actual) future) **
    ((origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome first origin = Just
       (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
         (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
         (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} [registeredStep 1,registeredStep 2])),
     ReachedParentSlots (appendTransitions (canonicalWhole publishingReadySource actual) future)))
returnedAllParentStages actual future = case parentContinuationStage (registeredStep 0) [registeredStep 1,registeredStep 2] SuffixHere of
  (first ** reads) => case liftRegisteredReturnStage actual future first
    (\origin => (Just (IteratorYielded (setEffectTable @{fst fixtureDictionaries} 0 emptyContext origin)
      (yieldedInverseEffectMap (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (MkCoeffectSpec [] UniqueNil) id)
      (MkIteratorContinuation {deps = []} {provision = MkCoeffectSpec [] UniqueNil} [registeredStep 1,registeredStep 2])) ** reads origin)) of
    (actualFirst ** actualReads) => (actualFirst ** (actualReads, returnedParentSlots actual future))
