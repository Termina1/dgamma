module DGamma.CP5L3R51ReadSpineSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R48YieldAtOffset
import DGamma.CP5L3R51MeasuredPrefix
import DGamma.CP5L3R51OffsetBoundary
import DGamma.CP5L3R51PrependFrameSpan
import DGamma.CP5L3R51PrependYieldSpan
import DGamma.CP5L3R51RetainedSpan
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original installed suffix, isolate precisely the intervening
||| frames at an existing literal offset. There is no nominated earlier cut.
public export
0 l3r51ReadSpineSpan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {program, rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} -> {offset : Nat} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (spine : L3R48UndoSpine nameEq keyEq actor component view tape program startUndo endUndo) ->
  (position : L3R48ProgramOffset program offset step rest) ->
  L3R51RetainedSpan nameEq keyEq actor component view
    (beforeActionOccurrence (atYieldOccurrence (l3r48YieldAtOffset spine position))) offset
l3r51ReadSpineSpan {nameEq} {keyEq} {actor} {component} {view} {step} {rest} {offset}
    (L3R48SpineFrame _ _ _ _ _ {first} {middle} {finalState} {edge} {tail} role next) position =
  see (l3r48YieldAtOffset next position) Refl (l3r51ReadSpineSpan next position)
  where
    0 see : (observed : L3R48LocatedYield nameEq keyEq actor tail component view step rest) ->
      l3r48YieldAtOffset next position = observed ->
      L3R51RetainedSpan nameEq keyEq actor component view (beforeActionOccurrence (atYieldOccurrence observed)) offset ->
      L3R51RetainedSpan nameEq keyEq actor component view
        (beforeActionOccurrence (atYieldOccurrence (l3r48YieldAtOffset
          (L3R48SpineFrame nameEq keyEq actor component view {first} {middle} {finalState} {edge} {tail} role next) position))) offset
    see (MkL3R48LocatedYield (MkLocatedActionOccurrence _ _ _ _ _ _ _) _ _) exact measured =
      rewrite exact in l3r51PrependFrameSpan edge role measured
l3r51ReadSpineSpan {first} (L3R48SpineYield _ _ _ _ _ _ _) L3R48OffsetHere =
  MkL3R51RetainedSpan first NoTransitions NoTransitions Refl
    (L3R51AtOpening _ _ _ _ _) Z L3R51PrefixEnd
l3r51ReadSpineSpan {nameEq} {keyEq} {actor} {component} {view} {step} {rest}
    (L3R48SpineYield _ _ _ _ _ {first} {middle} {finalState} {edge} {tail} native next) (L3R48OffsetThere {offset} position) =
  see (l3r48YieldAtOffset next position) Refl (l3r51ReadSpineSpan next position)
  where
    0 see : (observed : L3R48LocatedYield nameEq keyEq actor tail component view step rest) ->
      l3r48YieldAtOffset next position = observed ->
      L3R51RetainedSpan nameEq keyEq actor component view (beforeActionOccurrence (atYieldOccurrence observed)) offset ->
      L3R51RetainedSpan nameEq keyEq actor component view
        (beforeActionOccurrence (atYieldOccurrence (l3r48YieldAtOffset
          (L3R48SpineYield nameEq keyEq actor component view {first} {middle} {finalState} {edge} {tail} native next)
          (L3R48OffsetThere position)))) (S offset)
    see (MkL3R48LocatedYield (MkLocatedActionOccurrence _ _ _ _ _ _ _) _ _) exact measured =
      rewrite exact in l3r51PrependYieldSpan edge native measured
l3r51ReadSpineSpan (L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ _) position = case position of _ impossible
l3r51ReadSpineSpan (L3R48SpineDone _ _ _ _ _ _ _ _) position = case position of _ impossible
