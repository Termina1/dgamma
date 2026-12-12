module DGamma.R240OriginalRootBegin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240RootActivationPair
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The literal root edge from the original R239 family.
public export
r240SourceRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  Transition (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (sourceRegistry input))
    (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root)
      (sourceRegistry input) (sourceRootAbsent input)))
r240SourceRoot {name} {key} {value} {world} {error} {nameEq} {keyEq} {root} {component} input =
  Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input)

||| Finish is the first source suffix edge. The continuation is arbitrary
||| and remains part of the trace indexed by the original full bundle.
public export
r240SourceSuffix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} ->
  Transitions (sourceFinished input) final -> Transitions (sourceOpened input) final
r240SourceSuffix {nameEq} {keyEq} {actor} input tail =
  MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input)) tail

||| An arbitrary earlier and nonempty core frame from R239, its original
||| root/Begin pair, then its actual Finish and tail at their original cut.
export
r240OriginalWithTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} ->
  Transitions (sourceFinished input) final -> Transitions (sourceFirst input) final
r240OriginalWithTail input tail = appendTransitions (r239Front input)
  (MoreTransitions (r240SourceRoot input) (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input tail)))

||| Derive the early Begin from the original checked reader; derive WF at
||| the real root cut from the nonempty aligned owner core.
export
0 r240BeginDiamond :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) ->
  LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))
r240BeginDiamond {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises =
  atOriginalBegin (crossingEarlyOpening (r239OriginalBeginView nameEq keyEq owner actor root component input))
  where
    0 atOriginalBegin : {earlyEnd : SystemState name key value world error} ->
      (opening : BeginStep nameEq keyEq actor (MkSystemState (sourceAmbient input) (sourceRegistry input)) earlyEnd) ->
      LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))
    atOriginalBegin opening = r240RootOADiamond
      (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
      (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) Refl premises
      root component Refl (PaperBeginStep Refl Refl) (foreignToRoot input)
      (beginTransition opening) (AlignedStep (LBegin actor) LBeginTag (beginEquation opening) NoTransitions AlignedEnd)
      Refl Refl (nonemptyAlignedCutValid nameEq keyEq (sourceCoreHead input) (sourceCoreTail input) (sourceCoreAligned input))

||| Execute the frozen suffix producer on the physical original tape and
||| its derived O/A diamond. The output owns the reached tape and bundle.
export
0 r240FirstSwap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  AdjacentSwapResult name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail)
    (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
r240FirstSwap {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises =
  adjacentSwapSuffixSpike nameEq keyEq protocol (r240OriginalWithTail input tail)
    (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail)
    Refl premises (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
    (r240RootPairExternal (r240SourceRoot input) (beginTransition (sourceOpening input)) root component Refl Refl
      (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises))

||| One actual O/A finite node. Its target is the result's own tape with a
||| nonempty replayed Finish suffix, not a separately licensed trajectory.
export
0 r240FirstFinite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (swappedTrace (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises))
r240FirstFinite protocol nameEq keyEq owner actor root component input tail premises =
  FiniteAdjacentSwapStep (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
    (beginTransition (sourceOpening input)) (r240SourceSuffix input tail)
    (AdjacentOrchestrationActivation (r240SourceRoot input) (beginTransition (sourceOpening input))
      (PaperInsertStep Refl) (PaperBeginStep Refl Refl))
    (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
    (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)
    (swappedTrace (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)) FiniteAdjacentSwapDone
