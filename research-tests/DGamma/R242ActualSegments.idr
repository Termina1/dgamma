module DGamma.R242ActualSegments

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
import DGamma.R242Segments
import DGamma.R242SegmentsAtNode
import Decidable.Equality

%default total
%unbound_implicits off

||| The three segments are on the exact output indexed by r240TwoFinite.
||| Observe the dependent pair returned by r240SecondSwap, then use its
||| very own view and result and the exact first result's seal.
public export
0 r242ActualThreeSegments :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component
    (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
r242ActualThreeSegments {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty =
  observe (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
    (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)
    (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)
  where
    0 observe :
      (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))) ->
      (firstResult : AdjacentSwapResult name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) diamond) ->
      (second : (view : R240SuffixHead (replayedSuffix firstResult) (LAdvance actor) **
        R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace firstResult)
          (appendTransitions (r239Front input) (MoreTransitions (movedRight diamond) NoTransitions))
          (movedLeft diamond) (suffixHead view) (suffixRest view))) ->
      R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component
        (swappedTrace (finishResult (DPair.snd second)))
    observe diamond firstResult (view ** node) = r242SegmentsAtSecondNode protocol nameEq keyEq
      (r239Front input) (movedRight diamond) (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input)) tail
      (replayedSuffix firstResult) view (sealedSuffixReplay firstResult) (movedLeft diamond) node actor root component
      (movedRightAction diamond) (movedRightTag diamond) Refl
      (r240SealedHeadTag (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
        (beginTransition (sourceOpening input)) (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))
        tail diamond firstResult view)
      (movedLeftAction diamond) (movedLeftTag diamond)
