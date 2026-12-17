module DGamma.R262AlignTargetCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262TargetCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Project alignment of each exact segment from this same terminal
||| cursor's bundle. Alignment of the core is not inferred from its word.
public export
0 r262AlignTargetCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {word : List (Action name key value world error, RuleTag)} -> {run : R259RootRun fuel packet} ->
  (interval : R261TargetInterval word run) ->
  (cut : R262TargetCut (cursorTrace (rootCursor (targetRootCursor interval))) position word root component) ->
  (AlignedTransitions name key world error value nameEq keyEq (targetBefore cut),
   AlignedTransitions name key world error value nameEq keyEq (targetCore cut),
   AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)))
r262AlignTargetCut {name} {key} {world} {error} {value} {nameEq} {keyEq} interval cut =
  case alignedAppendSplit (targetBefore cut)
    (appendTransitions (targetCore cut) (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)))
    (replace {p = AlignedTransitions name key world error value nameEq keyEq}
      (sym (targetCutExact cut)) (replayAligned (cursorBundle (rootCursor (targetRootCursor interval))))) of
    (before, remaining) =>
      case alignedAppendSplit (targetCore cut) (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)) remaining of
        (core, after) => (before, core, after)
