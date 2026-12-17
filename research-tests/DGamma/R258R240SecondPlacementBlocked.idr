module DGamma.R258R240SecondPlacementBlocked

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R258MovedRootPlacementBlocked
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual second R240 tape is not an A8 canonical target. Both
||| availability reads use the two certified root cells at this exact
||| replay boundary, not a rescheduled fixture or a replacement license.
public export
0 r258R240SecondPlacementBlocked :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final, support : SystemState name key value world error} -> {order : List name} ->
  (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  Not (CanonicalInputPlacement name key world error value nameEq keyEq support order (r240OriginalWithTail input tail)
    (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))))
r258R240SecondPlacementBlocked {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input
    {support} {order} tail premises empty =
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
      Not (CanonicalInputPlacement name key world error value nameEq keyEq support order (r240OriginalWithTail input tail)
        (swappedTrace (finishResult (DPair.snd second))))
    observe d1 n1 (view ** finish) =
      r258MovedRootPlacementBlocked (swappedTrace n1) (appendTransitions (r239Front input) (MoreTransitions (movedRight d1) NoTransitions))
        (movedLeft d1) (suffixHead view) (suffixRest view) (finishDiamond finish) (finishResult finish)
        (swappedPremises n1) (movedLeftAction d1)
        (cong (\action => rootInputAtSource name key world error value nameEq action (swappedMiddle d1)) (suffixAction view))
