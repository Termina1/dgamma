module DGamma.R243ReachedCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R243ActualCrossing
import Decidable.Equality

%default total
%unbound_implicits off

||| Seed a subsequent local crossing from the already reached tape. The
||| full premises are the second node's own; uniqueness propagates from
||| explicit original uniqueness through the same two-node plan.
public export
0 r243ReachedCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq (r240OriginalWithTail input tail)) ->
  (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) **
    the (reachedEnd : SystemState name key value world error ** Transitions (sourceFirst input) reachedEnd)
      (cursorFinal cursor ** cursorTrace cursor) =
    (replayedFinal (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))) **
      swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))))
r243ReachedCursor {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty unique =
  make (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (swappedPremises (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (DPair.fst (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty))
  where
    0 make : {reachedEnd : SystemState name key value world error} -> (target : Transitions (sourceFirst input) reachedEnd) ->
      ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
      FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) target ->
      (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) **
        the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
          (cursorFinal cursor ** cursorTrace cursor) = (reachedEnd ** target))
    make {reachedEnd} target bundle chain =
      (MkO19ReachedCursor reachedEnd target bundle
        (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq chain unique) chain ** Refl)
