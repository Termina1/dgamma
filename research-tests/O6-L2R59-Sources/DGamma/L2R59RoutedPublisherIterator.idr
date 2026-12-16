module DGamma.L2R59RoutedPublisherIterator

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R35LeafSuffix
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R59OpenedFourOnReturn
import DGamma.L2R59RootFourActualStage

%default total
%unbound_implicits off

||| Produce the actual publishing iterator on a reached release/root
||| route and its checked publisher/child suffix, without supplying an
||| opened-cell premise. Only this stage's evaluator is identified;
||| no cross-generator stability or full TraceIndependent is inferred.
export
0 routedRootFourIterator : {0 initial, cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {released : Registry Nat Bool (\_ => Unit) Unit String} -> {word : List Nat} ->
  (past : Transitions initial (MkSystemState () released)) ->
  (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] cut) ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 4
    (appendTransitions (appendTransitions past (releaseRouteTrace route))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life))) **
    (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin =
      iteratorStageOutcomeComponentData (fst fixtureDictionaries) (snd fixtureDictionaries) 4
        (publishingRoot True) EmptyView (publishingStep True) [] origin)
routedRootFourIterator past route firstLife secondLife life =
  rootFourStageOnRoster (appendTransitions past (releaseRouteTrace route)) firstLife secondLife life
    (openedFourRowOnReturn route firstLife secondLife)
