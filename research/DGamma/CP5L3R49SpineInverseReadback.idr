module DGamma.CP5L3R49SpineInverseReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R48YieldAtOffset
import DGamma.CP5L3R49SpineInverseAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Resolving the offset to a physical occurrence retains exactly the
||| inverse read by the spine cursor. Prepending a physical edge to the
||| located occurrence does not change the stored native evaluation.
public export
0 l3r49SpineInverseReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, finalState : SystemState name key value world error} -> {tape : Transitions first finalState} ->
  {program, rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} -> {offset : Nat} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (spine : L3R48UndoSpine nameEq keyEq actor component view tape program startUndo endUndo) ->
  (position : L3R48ProgramOffset program offset step rest) ->
  stageInverse (nativeEvaluation (atYieldNative (l3r48YieldAtOffset spine position))) = l3r49SpineInverseAt spine position
l3r49SpineInverseReadback {nameEq} {keyEq} {actor} {component} {view} {step} {rest}
    (L3R48SpineFrame _ _ _ _ _ {first} {middle} {finalState} {edge} {tail} role next) position =
  see (l3r48YieldAtOffset next position) Refl
  where
    0 see : (observed : L3R48LocatedYield nameEq keyEq actor tail component view step rest) ->
      l3r48YieldAtOffset next position = observed ->
      stageInverse (nativeEvaluation (atYieldNative (l3r48YieldAtOffset (L3R48SpineFrame nameEq keyEq actor component view {first} {middle} {finalState} {edge} {tail} role next) position))) =
      l3r49SpineInverseAt next position
    see (MkL3R48LocatedYield (MkLocatedActionOccurrence _ _ _ _ _ _ _) _ _) exact =
      rewrite exact in trans (sym (cong (\located => stageInverse (nativeEvaluation (atYieldNative located))) exact))
        (l3r49SpineInverseReadback next position)
l3r49SpineInverseReadback (L3R48SpineYield _ _ _ _ _ _ _) L3R48OffsetHere = Refl
l3r49SpineInverseReadback {nameEq} {keyEq} {actor} {component} {view} {step} {rest}
    (L3R48SpineYield _ _ _ _ _ {first} {middle} {finalState} {edge} {tail} native next) (L3R48OffsetThere position) =
  see (l3r48YieldAtOffset next position) Refl
  where
    0 see : (observed : L3R48LocatedYield nameEq keyEq actor tail component view step rest) ->
      l3r48YieldAtOffset next position = observed ->
      stageInverse (nativeEvaluation (atYieldNative (l3r48YieldAtOffset (L3R48SpineYield nameEq keyEq actor component view {first} {middle} {finalState} {edge} {tail} native next) (L3R48OffsetThere position)))) =
      l3r49SpineInverseAt next position
    see (MkL3R48LocatedYield (MkLocatedActionOccurrence _ _ _ _ _ _ _) _ _) exact =
      rewrite exact in trans (sym (cong (\located => stageInverse (nativeEvaluation (atYieldNative located))) exact))
        (l3r49SpineInverseReadback next position)
l3r49SpineInverseReadback (L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ _) position = case position of _ impossible
l3r49SpineInverseReadback (L3R48SpineDone _ _ _ _ _ _ _ _) position = case position of _ impossible
