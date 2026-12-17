module DGamma.R240ActualOutcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.R236NativeTape
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239PhysicalTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Three typed, absolute, physical positions on one actual tape, measured
||| after the retained earlier/core frame rather than from an action word.
public export
record R240ReachedSites
  {name, key, world, error : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error}
  (actor, root : name) (component : Component key value world error)
  (cut : Nat) (tape : Transitions initial final) where
  constructor MkR240ReachedSites
  reachedBeginSite : R239MeasuredSite (LBegin actor) LBeginTag cut tape
  reachedFinishSite : R239MeasuredSite (LAdvance actor) LFinishTag (cut + 1) tape
  reachedRootSite : R239MeasuredSite (OInsert root Root component) OInsertTag (cut + 2) tape

||| Measure a physical split, certifying both that cell's action and tag.
export
0 r240MeasureLabelled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, next, final : SystemState name key value world error} ->
  (tape : Transitions initial final) -> (front : Transitions initial first) ->
  (edge : Transition first next) -> (rest : Transitions next final) ->
  appendTransitions front (MoreTransitions edge rest) = tape ->
  {action : Action name key value world error} -> {tag : RuleTag} -> {ordinal : Nat} ->
  transitionAction edge = action -> transitionTag edge = tag -> transitionCount front = ordinal ->
  R239MeasuredSite action tag ordinal tape
r240MeasureLabelled {first} {next} tape front edge rest split label rule measured =
  MkR239MeasuredSite (MkLocatedActionOccurrence first next front edge rest label split) measured rule

||| Consume the reached full decomposition to read the three successive
||| slots—including the first cell before the second swapped pair.
export
0 r240ThreeSitesFromDecomposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, middle, near, afterRoot, final : SystemState name key value world error} ->
  (tape : Transitions initial final) -> (front : Transitions initial first) ->
  (opening : Transition first middle) -> (finishing : Transition middle near) -> (inserted : Transition near afterRoot) ->
  (suffix : Transitions afterRoot final) ->
  appendTransitions front (MoreTransitions opening (MoreTransitions finishing (MoreTransitions inserted suffix))) = tape ->
  (actor, root : name) -> (component : Component key value world error) ->
  transitionAction opening = LBegin actor -> transitionTag opening = LBeginTag ->
  transitionAction finishing = LAdvance actor -> transitionTag finishing = LFinishTag ->
  transitionAction inserted = OInsert root Root component -> transitionTag inserted = OInsertTag ->
  R240ReachedSites actor root component (transitionCount front) tape
r240ThreeSitesFromDecomposition tape front opening finishing inserted suffix split actor root component openAction openTag finishAction finishTag insertAction insertTag =
  MkR240ReachedSites
    (r240MeasureLabelled tape front opening (MoreTransitions finishing (MoreTransitions inserted suffix)) split openAction openTag Refl)
    (r240MeasureLabelled tape (appendTransitions front (MoreTransitions opening NoTransitions)) finishing (MoreTransitions inserted suffix)
      (trans (appendTransitionsAssociative front (MoreTransitions opening NoTransitions) (MoreTransitions finishing (MoreTransitions inserted suffix))) split)
      finishAction finishTag (r236NativeAppendCount front (MoreTransitions opening NoTransitions)))
    (r240MeasureLabelled tape (appendTransitions front (MoreTransitions opening (MoreTransitions finishing NoTransitions))) inserted suffix
      (trans (appendTransitionsAssociative front (MoreTransitions opening (MoreTransitions finishing NoTransitions)) (MoreTransitions inserted suffix)) split)
      insertAction insertTag (r236NativeAppendCount front (MoreTransitions opening (MoreTransitions finishing NoTransitions))))

||| Flatten after an actual second frozen node, obtaining its two moved
||| cells and the retained initial Begin, not any matching source word.
export
0 r240SitesFromSecondNode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, cut, first, middle, last, final : SystemState name key value world error} ->
  {current : Transitions initial final} ->
  (front : Transitions initial cut) -> (opening : Transition cut first) ->
  {left : Transition first middle} -> {right : Transition middle last} -> {remaining : Transitions last final} ->
  (node : R240FinishSwap name key world error value protocol nameEq keyEq current
    (appendTransitions front (MoreTransitions opening NoTransitions)) left right remaining) ->
  (actor, root : name) -> (component : Component key value world error) ->
  transitionAction opening = LBegin actor -> transitionTag opening = LBeginTag ->
  transitionAction right = LAdvance actor -> transitionTag right = LFinishTag ->
  transitionAction left = OInsert root Root component -> transitionTag left = OInsertTag ->
  R240ReachedSites actor root component (transitionCount front) (swappedTrace (finishResult node))
r240SitesFromSecondNode front opening node actor root component openAction openTag finishAction finishTag rootAction rootTag =
  r240ThreeSitesFromDecomposition (swappedTrace (finishResult node)) front opening
    (movedRight (finishDiamond node)) (movedLeft (finishDiamond node)) (replayedSuffix (finishResult node))
    (trans (sym (appendTransitionsAssociative front (MoreTransitions opening NoTransitions)
      (MoreTransitions (movedRight (finishDiamond node)) (MoreTransitions (movedLeft (finishDiamond node)) (replayedSuffix (finishResult node))))))
      (sym (swappedDecomposition (finishResult node))))
    actor root component openAction openTag
    (trans (movedRightAction (finishDiamond node)) finishAction) (trans (movedRightTag (finishDiamond node)) finishTag)
    (trans (movedLeftAction (finishDiamond node)) rootAction) (trans (movedLeftTag (finishDiamond node)) rootTag)

||| Select the actual returned Begin, Finish, root in that order. Finish's
||| rule is sourced from the first node's sealed, ordinal-tied suffix head.
export
0 r240ActualReachedSites :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  R240ReachedSites actor root component (transitionCount (r239Front input))
    (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
r240ActualReachedSites {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty =
  select (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
    (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)
    (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)
  where
    0 select :
      (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))) ->
      (result : AdjacentSwapResult name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) diamond) ->
      (computed : (view : R240SuffixHead (replayedSuffix result) (LAdvance actor) **
        R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace result)
          (appendTransitions (r239Front input) (MoreTransitions (movedRight diamond) NoTransitions))
          (movedLeft diamond) (suffixHead view) (suffixRest view))) ->
      R240ReachedSites actor root component (transitionCount (r239Front input))
        (swappedTrace (finishResult (DPair.snd computed)))
    select diamond result (view ** node) = r240SitesFromSecondNode (r239Front input) (movedRight diamond) node actor root component
      (movedRightAction diamond) (movedRightTag diamond) (suffixAction view)
      (r240SealedHeadTag (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
        (beginTransition (sourceOpening input)) (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))
        tail diamond result view)
      (movedLeftAction diamond) (movedLeftTag diamond)

||| A consumer receives typed physical sites, the full reached capital, and
||| whole-trace external-input order on the exact two-node output.
export
0 r240ActualReachedOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (R240ReachedSites actor root component (transitionCount (r239Front input))
      (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))),
   ReplayInvariantBundle name key world error value protocol nameEq keyEq
      (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))),
   SameExternalOrchestration nameEq (r240OriginalWithTail input tail)
      (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))))
r240ActualReachedOutcome protocol nameEq keyEq owner actor root component input tail premises empty =
  (r240ActualReachedSites protocol nameEq keyEq owner actor root component input tail premises empty,
    swappedPremises (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))),
    o19FiniteSameExternalInputs nameEq (r240TwoFinite protocol nameEq keyEq owner actor root component input tail premises empty))
