module DGamma.CP5L3R49SpineHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R49SpineInverseAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The first yield and its actual residual spine, with exact head and
||| successor-offset readback into the input spine. No state or callback
||| is rebuilt when skipping the original physical frames.
public export
record L3R49SpineHead
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key} {actor : name}
  {component : Component key value world error} {view : View name (dependencies (componentDependencies component))}
  {first, finalState : SystemState name key value world error} {tape : Transitions first finalState}
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)}
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))}
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)}
  (0 spine : L3R48UndoSpine nameEq keyEq actor component view tape (step :: rest) startUndo endUndo) where
  constructor MkL3R49SpineHead
  0 headOrigin : SystemState name key value world error
  0 headTarget : SystemState name key value world error
  0 headEdge : Transition headOrigin headTarget
  0 residualTape : Transitions headTarget finalState
  0 headNative : L3R48NativeYield nameEq keyEq actor headEdge component view step rest startUndo
  0 residualSpine : L3R48UndoSpine nameEq keyEq actor component view residualTape rest
    (pushLocalUndo @{keyEq} (componentProvisions component) startUndo (stageInverse (nativeEvaluation headNative))) endUndo
  0 headReadback : l3r49SpineInverseAt spine L3R48OffsetHere = stageInverse (nativeEvaluation headNative)
  0 residualReadback :
    {next : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
    {suffix : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
    {offset : Nat} -> (position : L3R48ProgramOffset rest offset next suffix) ->
    l3r49SpineInverseAt spine (L3R48OffsetThere position) = l3r49SpineInverseAt residualSpine position
