module DGamma.R258R240RootStages

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R258RootCursorPair
import DGamma.R258RootStages
import Decidable.Equality

%default total
%unbound_implicits off

||| Run the two genuine R240 O/A producers on the original R239 family.
||| No target cursor, replacement suffix, neighboring episode, or target
||| uniqueness is supplied by the caller.
public export
0 r258R240RootStages :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq (r240OriginalWithTail input tail) ->
  R258RootCursorPair name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (swappedTrace (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises))
    (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    root component (transitionCount (r239Front input))
r258R240RootStages {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty unique =
  observe (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
    (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)
    (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)
  where
    0 observe :
      (d1 : LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))) ->
      (n1 : AdjacentSwapResult name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) d1) ->
      (second : (view : R240SuffixHead (replayedSuffix n1) (LAdvance actor) **
        R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace n1)
          (appendTransitions (r239Front input) (MoreTransitions (movedRight d1) NoTransitions))
          (movedLeft d1) (suffixHead view) (suffixRest view))) ->
      R258RootCursorPair name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (swappedTrace n1) (swappedTrace (finishResult (DPair.snd second))) root component (transitionCount (r239Front input))
    observe d1 n1 (view ** finish) =
      r258RootStages (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
        (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) d1 n1 view finish Refl Refl Refl Refl
        (r240SealedHeadTag (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
          (beginTransition (sourceOpening input)) (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))
          tail d1 n1 view) unique
