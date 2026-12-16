module DGamma.L2R59RootFourActualStage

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

%default total
%unbound_implicits off

||| Select the actually executed Root4 Finish iterator on the authentic
||| roster suffix. Its runtime descriptor is the publishing callback,
||| not the no-iterator Finish of the older inert-root fixture.
export
0 rootFourStageOnRoster : {0 initial, cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions initial cut) ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (0 openedRow : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubOpened secondLife)) = Just
    (setFiberLifecycle (freshFiber (publishingRoot True) Root) (Reloading [publishingStep True] id EmptyView))) ->
  (stage : IteratorStage Nat Bool Unit String (\_ => Unit) 4
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
      (publisherChildLeafRoster firstLife secondLife life))) **
    (origin : EffectState Nat Bool (\_ => Unit) Unit) -> iteratorStageOutcome stage origin =
      iteratorStageOutcomeComponentData (fst fixtureDictionaries) (snd fixtureDictionaries) 4
        (publishingRoot True) EmptyView (publishingStep True) [] origin)
rootFourStageOnRoster {initial} {cut} past firstLife secondLife life openedRow = (stage ** \origin => Refl)
  where
    0 shift : {0 first, via, end, before, after : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (beforeTape : Transitions first via) -> {0 suffix : Transitions via end} ->
      {0 picked : Transition before after} -> OccursIn picked suffix -> OccursIn picked (appendTransitions beforeTape suffix)
    shift NoTransitions picked = picked
    shift (MoreTransitions _ rest) picked = OccursLater (shift rest picked)

    0 finish : Transition (pubOpened secondLife) (pubEnd secondLife)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4) LFinishTag (pubFinished secondLife)

    0 suffix : Transitions cut (childReached life)
    suffix = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster firstLife secondLife life)

    0 stage : IteratorStage Nat Bool Unit String (\_ => Unit) 4 (appendTransitions past suffix)
    stage = StageFromAdvance (fst fixtureDictionaries) (snd fixtureDictionaries) 4 LFinishTag (pubFinished secondLife)
      (shift past {suffix = suffix} {picked = finish} (OccursLater (OccursLater (OccursLater OccursHere))))
      (setFiberLifecycle (freshFiber (publishingRoot True) Root) (Reloading [publishingStep True] id EmptyView)) openedRow
      [publishingStep True] id EmptyView Refl (publishingStep True) [] SuffixHere
