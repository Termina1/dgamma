module DGamma.CP5L3R51PrependYieldSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R51OffsetBoundary
import DGamma.CP5L3R51RetainedSpan
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The first skipped yield becomes the boundary if the tail has not skipped
||| any more yields. Otherwise it only extends the tape before that boundary.
public export
0 l3r51PrependYieldSpan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {start, middle, origin : SystemState name key value world error} ->
  {actualPrefix : Transitions middle origin} -> {offset : Nat} ->
  {head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {startUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (edge : Transition start middle) ->
  (0 yielded : L3R48NativeYield nameEq keyEq actor edge component view head remaining startUndo) ->
  L3R51RetainedSpan nameEq keyEq actor component view actualPrefix offset ->
  L3R51RetainedSpan nameEq keyEq actor component view (MoreTransitions edge actualPrefix) (S offset)
l3r51PrependYieldSpan {middle} edge yielded
    (MkL3R51RetainedSpan _ _ span split (L3R51AtOpening _ _ _ _ _) width frames) =
  MkL3R51RetainedSpan middle (MoreTransitions edge NoTransitions) span
    (cong (MoreTransitions edge) split) (L3R51AfterYield _ _ _ _ _ NoTransitions yielded) width frames
l3r51PrependYieldSpan edge _
    (MkL3R51RetainedSpan anchor _ span split
      (L3R51AfterYield _ _ _ _ _ {edge = priorYield} beforeYield native) width frames) =
  MkL3R51RetainedSpan anchor (appendTransitions (MoreTransitions edge beforeYield) (MoreTransitions priorYield NoTransitions)) span
    (cong (MoreTransitions edge) split) (L3R51AfterYield _ _ _ _ _ (MoreTransitions edge beforeYield) native) width frames
