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
