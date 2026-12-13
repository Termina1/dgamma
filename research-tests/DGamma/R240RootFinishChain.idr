module DGamma.R240RootFinishChain

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240RootActivationPair
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240FinishAtReturnedCut
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic second node retains the opaque reached result, not just
||| its projection to a tape with a matching action word.
||| The producer constructs a one-step derivation explicitly with Step
||| and Done; finishLocalStep itself is typed as a finite derivation.
public export
record R240FinishSwap
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, first, middle, last, final : SystemState name key value world error}
  (current : Transitions initial final) (front : Transitions initial first)
  (left : Transition first middle) (right : Transition middle last) (remaining : Transitions last final) where
  constructor MkR240FinishSwap
  finishDiamond : LocalRelationalDiamond name key world error value nameEq keyEq left right
  finishResult : AdjacentSwapResult name key world error value protocol nameEq keyEq current front left right remaining finishDiamond
  finishLocalStep : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq current (swappedTrace finishResult)

||| Once the reached split, actual labels, and early checked equation have
||| been observed, invoke the frozen producer on that very reached bundle.
export
0 r240ProduceRootFinish :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, first, middle, last, final, earlyEnd : SystemState name key value world error} ->
  (current : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (remaining : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right remaining)) = current ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq current ->
  (root, actor : name) -> (component : Component key value world error) ->
  transitionAction left = OInsert root Root component -> transitionAction right = LAdvance actor -> transitionTag right = LFinishTag ->
  Not (actor = root) -> registryWellFormed @{nameEq} @{keyEq} first = True ->
  checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) first = Just (LFinishTag, earlyEnd) ->
  R240FinishSwap name key world error value protocol nameEq keyEq current front left right remaining
r240ProduceRootFinish {name} {key} {world} {error} {value} protocol nameEq keyEq
    current front left right remaining split premises root actor component rootAction finishAction finishTag distinct valid earlyChecked =
  follow (r240RootOADiamond current front left right remaining split premises root component rootAction
    (PaperFinishStep finishAction finishTag)
    (\same => distinct (trans (sym (trans (o19TransitionActorOwner right) (cong actionOwner finishAction))) same))
    (Fired nameEq keyEq (LAdvance actor) LFinishTag earlyChecked)
    (AlignedStep (LAdvance actor) LFinishTag earlyChecked NoTransitions AlignedEnd) (sym finishAction) (sym finishTag) valid)
  where
    0 close : (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
      (result : AdjacentSwapResult name key world error value protocol nameEq keyEq current front left right remaining diamond) ->
      R240FinishSwap name key world error value protocol nameEq keyEq current front left right remaining
    close diamond result = MkR240FinishSwap diamond result
      (FiniteAdjacentSwapStep current front left right remaining
        (AdjacentOrchestrationActivation left right (PaperInsertStep rootAction) (PaperFinishStep finishAction finishTag))
        diamond result (swappedTrace result) FiniteAdjacentSwapDone)

    0 follow : LocalRelationalDiamond name key world error value nameEq keyEq left right ->
      R240FinishSwap name key world error value protocol nameEq keyEq current front left right remaining
    follow diamond = close diamond
      (adjacentSwapSuffixSpike nameEq keyEq protocol current front left right remaining split premises diamond
        (r240RootPairExternal left right root component rootAction (cong isLifecycleAction finishAction) diamond))

||| Feed the second O/A node from the exact first result's real suffix
||| head, split, moved root, reached premises and source-derived Finish.
export
0 r240ReachedFinishNode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) diamond) ->
  (view : R240SuffixHead (replayedSuffix result) (LAdvance actor)) ->
  componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = [] ->
  R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace result)
    (appendTransitions (r239Front input) (MoreTransitions (movedRight diamond) NoTransitions))
    (movedLeft diamond) (suffixHead view) (suffixRest view)
r240ReachedFinishNode {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail diamond result view empty =
  finishWith (r240FinishBeforeMovedRoot nameEq keyEq owner actor root component input diamond empty)
  where
    0 finishWith : (finished : SystemState name key value world error **
      checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) (swappedMiddle diamond) = Just (LFinishTag, finished)) ->
      R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace result)
        (appendTransitions (r239Front input) (MoreTransitions (movedRight diamond) NoTransitions))
        (movedLeft diamond) (suffixHead view) (suffixRest view)
    finishWith (_ ** early) = r240ProduceRootFinish protocol nameEq keyEq (swappedTrace result)
      (appendTransitions (r239Front input) (MoreTransitions (movedRight diamond) NoTransitions))
      (movedLeft diamond) (suffixHead view) (suffixRest view)
      (r240SecondDecomposition (r239Front input) diamond result view) (swappedPremises result)
      root actor component (trans (movedLeftAction diamond) Refl) (suffixAction view)
      (r240SealedHeadTag (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
        (beginTransition (sourceOpening input))
        (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input)) tail diamond result view)
      (foreignToRoot input) (r240MovedBeginValid nameEq keyEq diamond) early

||| The public second node has no caller-supplied reached proof or view.
||| Read the head from the actual produced first suffix, then cross it.
export
0 r240SecondSwap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = [] ->
  (view : R240SuffixHead (replayedSuffix (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)) (LAdvance actor) **
    R240FinishSwap name key world error value protocol nameEq keyEq
      (swappedTrace (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises))
      (appendTransitions (r239Front input) (MoreTransitions (movedRight (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)) NoTransitions))
      (movedLeft (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)) (suffixHead view) (suffixRest view))
r240SecondSwap {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty =
  observed (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
    (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)
  where
    0 observed :
      (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))) ->
      (result : AdjacentSwapResult name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) diamond) ->
      (view : R240SuffixHead (replayedSuffix result) (LAdvance actor) **
        R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace result)
          (appendTransitions (r239Front input) (MoreTransitions (movedRight diamond) NoTransitions))
          (movedLeft diamond) (suffixHead view) (suffixRest view))
    observed diamond result = pairWith
      (r240SealedHead nameEq keyEq (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))
        tail (replayedSuffix result) (sealedSuffixReplay result))
      where
        0 pairWith : (view : R240SuffixHead (replayedSuffix result) (LAdvance actor)) ->
          (selected : R240SuffixHead (replayedSuffix result) (LAdvance actor) **
            R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace result)
              (appendTransitions (r239Front input) (MoreTransitions (movedRight diamond) NoTransitions))
              (movedLeft diamond) (suffixHead selected) (suffixRest selected))
        pairWith view = (view ** r240ReachedFinishNode protocol nameEq keyEq owner actor root component input tail diamond result view empty)

||| Two actual frozen O/A transpositions share the intermediate tape and
||| carry the reached replay capital at each node, with Finish last crossed.
export
0 r240TwoFinite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
r240TwoFinite protocol nameEq keyEq owner actor root component input tail premises empty =
  o19AppendFinite (r240FirstFinite protocol nameEq keyEq owner actor root component input tail premises)
    (finishLocalStep (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))
