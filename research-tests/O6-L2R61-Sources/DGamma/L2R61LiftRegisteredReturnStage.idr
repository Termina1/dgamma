module DGamma.L2R61LiftRegisteredReturnStage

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

%default total
%unbound_implicits off

||| Lift an independently produced native Parent0 stage along the whole
||| actual return and a checked continuation. The equality used is just
||| the common ten-edge stem and native append association.
export
0 liftRegisteredReturnStage : (actual : CanonicalReleaseReturn publishingReadySource) ->
  {last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (future : Transitions (canonicalDestination publishingReadySource actual) last) ->
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 0 siblingPrefix) ->
  (readback : (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
    (out : Maybe (IteratorStageOutcome Nat Bool (\_ => Unit) Unit String) ** iteratorStageOutcome stage origin = out)) ->
  (lifted : IteratorStage Nat Bool Unit String (\_ => Unit) 0 (appendTransitions (canonicalWhole publishingReadySource actual) future) **
    (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome lifted origin = DPair.fst (readback origin))
liftRegisteredReturnStage (anchor ** actual) {last} future stage readback =
  replace {p = Result} whole (appendRegisteredStage siblingPrefix suffix stage readback)
  where
    0 suffix : Transitions (siblingState 10) last
    suffix = appendTransitions (releaseRouteTrace (reorderedRoute (nativeReturn actual))) future

    0 Result : Transitions (siblingState 0) last -> Type
    Result tape = (lifted : IteratorStage Nat Bool Unit String (\_ => Unit) 0 tape **
      (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome lifted origin = DPair.fst (readback origin))

    0 whole : appendTransitions siblingPrefix suffix =
      appendTransitions (canonicalWhole publishingReadySource (anchor ** actual)) future
    whole = trans (cong (\past => appendTransitions past suffix) (sym parentStemAsPrefix))
      (sym (appendTransitionsAssociative (ownerRosterTape siblingParentStem)
        (releaseRouteTrace (reorderedRoute (nativeReturn actual))) future))
