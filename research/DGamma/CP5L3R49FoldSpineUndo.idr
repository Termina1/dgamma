module DGamma.CP5L3R49FoldSpineUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R49EmptySpineUndo
import DGamma.CP5L3R49ReadSpineHead
import DGamma.CP5L3R49SpineHead
import DGamma.CP5L3R49SpineInverseAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Lockstep recursion is on the common literal program, not physical
||| time. Each side drops only its own leading Frames before the paired
||| Yield. At the empty cursor both terminal accumulators are unchanged.
public export
0 l3r49FoldSpineUndo :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actorL, actorR : name} ->
  {component : Component key value world error} ->
  {viewL, viewR : View name (dependencies (componentDependencies component))} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {startL, startR, undoL, undoR : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (left : L3R48UndoSpine nameEq keyEq actorL component viewL tapeL program startL undoL) ->
  (right : L3R48UndoSpine nameEq keyEq actorR component viewR tapeR program startR undoR) ->
  AccumulatorRelated startL startR ->
  ({step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
    {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
    {offset : Nat} -> (position : L3R48ProgramOffset program offset step rest) ->
    (input : LocalState key value world (componentProvisions component)) ->
    LocalStateRuntimeRelated
      (l3r49SpineInverseAt left position (normalizeLocal @{keyEq} (componentProvisions component) input))
      (l3r49SpineInverseAt right position (normalizeLocal @{keyEq} (componentProvisions component) input))) ->
  AccumulatorRelated undoL undoR
l3r49FoldSpineUndo [] left right startAgreement _ = \input =>
  rewrite sym (l3r49EmptySpineUndo left) in
  rewrite sym (l3r49EmptySpineUndo right) in startAgreement input
l3r49FoldSpineUndo {keyEq} {component} {startL} {startR} (step :: rest) left right startAgreement stageAgreement =
  l3r49FoldSpineUndo rest (residualSpine (l3r49ReadSpineHead left)) (residualSpine (l3r49ReadSpineHead right))
    (pushLocalUndoRuntimeRelated keyEq (componentProvisions component) startL startR
      (stageInverse (nativeEvaluation (headNative (l3r49ReadSpineHead left))))
      (stageInverse (nativeEvaluation (headNative (l3r49ReadSpineHead right))))
      startAgreement (\input =>
        carry (normalizeLocal @{keyEq} (componentProvisions component) input)
          (headReadback (l3r49ReadSpineHead left))
          (headReadback (l3r49ReadSpineHead right))
          (stageAgreement L3R48OffsetHere input)))
    (\position, input =>
      carry (normalizeLocal @{keyEq} (componentProvisions component) input)
        (residualReadback (l3r49ReadSpineHead left) position)
        (residualReadback (l3r49ReadSpineHead right) position)
        (stageAgreement (L3R48OffsetThere position) input))
  where
    0 carry : {localInput : Type} ->
      {beforeL, beforeR, afterL, afterR : localInput -> LocalState key value world (componentProvisions component)} ->
      (at : localInput) -> beforeL = afterL -> beforeR = afterR ->
      LocalStateRuntimeRelated (beforeL at) (beforeR at) -> LocalStateRuntimeRelated (afterL at) (afterR at)
    carry _ Refl Refl related = related
