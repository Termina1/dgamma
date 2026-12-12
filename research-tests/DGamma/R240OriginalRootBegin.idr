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
export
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
export
r240SourceSuffix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} ->
  Transitions (sourceFinished input) final -> Transitions (sourceOpened input) final
r240SourceSuffix {nameEq} {keyEq} {actor} input tail =
  MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input)) tail
