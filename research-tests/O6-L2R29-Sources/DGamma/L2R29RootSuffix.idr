module DGamma.L2R29RootSuffix

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R5Extensional
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The suffix is an actual native path, restricted here to root births.
||| Every element is checked at its original state and uses the named Eq.
public export
data RootBirthSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> {initial, final : SystemState name key value world error} ->
  Transitions initial final -> Type where
  RootSuffixEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {state : SystemState name key value world error} ->
    RootBirthSuffix ne ke (the (Transitions state state) NoTransitions)
  RootSuffixMore : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {initial, middle, final : SystemState name key value world error} ->
    (root : name) -> (component : Component key value world error) -> (tag : RuleTag) ->
    (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root component) initial = Just (tag, middle)) ->
    (rest : Transitions middle final) -> RootBirthSuffix ne ke rest ->
    RootBirthSuffix ne ke (MoreTransitions (Fired {before = initial} {afterState = middle} ne ke (OInsert root Root component) tag checked) rest)

||| Opposite suffix replay retains native edges AND the frozen external
||| match on that exact replay, not merely a computed root list.
public export
record ReplayedRootSuffix (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (current : SystemState name key value world error)
  {initial, final : SystemState name key value world error} (original : Transitions initial final) where
  constructor MkReplayedRootSuffix
  suffixEnd : SystemState name key value world error
  suffixReplay : Transitions current suffixEnd
  0 suffixSameExternal : SameExternalOrchestration ne original suffixReplay
  0 suffixSameSnapshot : runtimeSnapshot final = runtimeSnapshot suffixEnd

||| Replay the remaining checked original suffix from the new local cut.
||| Applicability and snapshot coherent output of each native edge are
||| derived by checkedAcrossSnapshot; no terminal callback is required.
export
0 replayRootBirthSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (current : SystemState name key value world error) ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  RootBirthSuffix ne ke original ->
  (0 same : runtimeSnapshot initial = runtimeSnapshot current) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} current = True) ->
  ReplayedRootSuffix name key world error value ne current original
replayRootBirthSuffix ne ke current RootSuffixEnd same _ =
  MkReplayedRootSuffix current NoTransitions SameExternalOrchestrationEnd same
replayRootBirthSuffix ne ke current {initial} (RootSuffixMore {middle} root component tag checked rest native) same valid =
  case checkedAcrossSnapshot ne ke (OInsert root Root component) tag initial middle current checked same valid of
    MkCheckedSnapshotStep next now exact =>
      case replayRootBirthSuffix ne ke next native (sym exact)
        (checkedActionTargetValid ne ke (OInsert root Root component) current next tag now) of
        MkReplayedRootSuffix end tail external output =>
          MkReplayedRootSuffix end
            (MoreTransitions (Fired ne ke (OInsert root Root component) tag now) tail)
            (MatchExternalInput (OInsert root Root component)
              (Fired ne ke (OInsert root Root component) tag checked) rest (RootInsertStep Refl)
              (Fired ne ke (OInsert root Root component) tag now) tail (RootInsertStep Refl) Refl Refl external)
            output
