module DGamma.L2R35LeafSuffix

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native pairs, one successful Begin/Finish for each named actor in order.
||| The checks carry the same explicit dictionaries; the intermediate cuts
||| are not prescribed by an equality between proof-bearing registries.
public export
data EmptyLeafLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> List name -> SystemState name key value world error ->
  SystemState name key value world error -> Type where
  LeafLifeDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} ->
    {0 current : SystemState name key value world error} -> EmptyLeafLife ne ke [] current current
  LeafLifeThen : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 later : List name} ->
    {0 before, opened, finished, end : SystemState name key value world error} ->
    (actor : name) ->
    (0 beginChecked : checkedApplyAction @{ne} @{ke} (LBegin actor) before = Just (LBeginTag, opened)) ->
    (0 finishChecked : checkedApplyAction @{ne} @{ke} (LAdvance actor) opened = Just (LFinishTag, finished)) ->
    EmptyLeafLife ne ke later finished end -> EmptyLeafLife ne ke (actor :: later) before end

||| Erase only the extra certificate wrapper, retaining the actual checked
||| actions, tags, and state splice. This is the suffix used by consumers.
public export
0 leafLifeTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 start, finish : SystemState name key value world error} ->
  EmptyLeafLife ne ke roster start finish -> Transitions start finish
leafLifeTrace ne ke LeafLifeDone = NoTransitions
leafLifeTrace ne ke (LeafLifeThen actor begins finishes more) =
  MoreTransitions (Fired ne ke (LBegin actor) LBeginTag begins)
    (MoreTransitions (Fired ne ke (LAdvance actor) LFinishTag finishes) (leafLifeTrace ne ke more))

||| The replay itself owns its reached endpoint. The observation only
||| equates ordered snapshots, never full proof-state equality.
public export
record EmptyLeafReplay {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (roster : List name)
  (start : SystemState name key value world error)
  (originalFinish : SystemState name key value world error) where
  constructor MkEmptyLeafReplay
  leafFinish : SystemState name key value world error
  checkedLeafReplay : EmptyLeafLife ne ke roster start leafFinish
  0 leafExact : runtimeSnapshot leafFinish = runtimeSnapshot originalFinish

||| Replay the finite lifecycle continuation from an already reached checked
||| state. Each real edge supplies the next well-formedness proof; no target
||| applying result or final active/quiet fact is available as a premise.
export
0 replayEmptyLeafLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 originalStart, originalFinish : SystemState name key value world error} ->
  (origin : EmptyLeafLife ne ke roster originalStart originalFinish) ->
  (start : SystemState name key value world error) ->
  (0 same : runtimeSnapshot originalStart = runtimeSnapshot start) ->
  (0 valid : registryWellFormed @{ne} @{ke} start = True) ->
  EmptyLeafReplay ne ke roster start originalFinish
replayEmptyLeafLife ne ke LeafLifeDone start same valid = MkEmptyLeafReplay start LeafLifeDone (sym same)
replayEmptyLeafLife ne ke {originalStart} {originalFinish}
  (LeafLifeThen {opened} {finished} actor begins finishes later) start same valid =
  case checkedAcrossSnapshot ne ke (LBegin actor) LBeginTag originalStart opened start begins same valid of
    MkCheckedSnapshotStep opened' begins' sameOpen =>
      case checkedAcrossSnapshot ne ke (LAdvance actor) LFinishTag opened finished opened' finishes (sym sameOpen)
        (checkedActionTargetValid ne ke (LBegin actor) start opened' LBeginTag begins') of
        MkCheckedSnapshotStep finished' finishes' sameFinish =>
          case replayEmptyLeafLife ne ke later finished' (sym sameFinish)
            (checkedActionTargetValid ne ke (LAdvance actor) opened' finished' LFinishTag finishes') of
            MkEmptyLeafReplay final actualLower exact =>
              MkEmptyLeafReplay final (LeafLifeThen actor begins' finishes' actualLower) exact
