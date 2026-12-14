module DGamma.L2R60RootFiveActualStage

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
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R60OpenedFiveOnRoster

%default total
%unbound_implicits off

||| Root5's actual first Finish on the checked [5,4,3] suffix. Recover the
||| opened owner row from the native release/root route, not a row premise.
export
0 routedRootFiveIterator : {0 initial, cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {released : Registry Nat Bool (\_ => Unit) Unit String} -> {word : List Nat} ->
  (past : Transitions initial (MkSystemState () released)) ->
  (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] cut) ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 5
    (appendTransitions (appendTransitions past (releaseRouteTrace route))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life))) **
    (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin =
      iteratorStageOutcomeComponentData (fst fixtureDictionaries) (snd fixtureDictionaries) 5
        (publishingRoot False) EmptyView (publishingStep False) [] origin)
routedRootFiveIterator past route firstLife secondLife life = (stage ** \origin => Refl)
  where
    0 shift : {0 first, via, end, before, after : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (beforeTape : Transitions first via) -> {0 suffix : Transitions via end} ->
      {0 picked : Transition before after} -> OccursIn picked suffix -> OccursIn picked (appendTransitions beforeTape suffix)
    shift NoTransitions picked = picked
    shift (MoreTransitions _ rest) picked = OccursLater (shift rest picked)

    0 finish : Transition (pubOpened firstLife) (pubEnd firstLife)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag (pubFinished firstLife)

    0 suffix : Transitions cut (childReached life)
    suffix = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster firstLife secondLife life)

    0 stage : IteratorStage Nat Bool Unit String (\_ => Unit) 5
      (appendTransitions (appendTransitions past (releaseRouteTrace route)) suffix)
    stage = StageFromAdvance (fst fixtureDictionaries) (snd fixtureDictionaries) 5 LFinishTag (pubFinished firstLife)
      (shift (appendTransitions past (releaseRouteTrace route)) {suffix = suffix} {picked = finish} (OccursLater OccursHere))
      (setFiberLifecycle (freshFiber (publishingRoot False) Root) (Reloading [publishingStep False] id EmptyView))
      (openedFiveRowOnRoster route firstLife)
      [publishingStep False] id EmptyView Refl (publishingStep False) [] SuffixHere
