module DGamma.CP5L3R48YieldAtOffset

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48UndoSpine
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a literal program offset to its actual physical Advance. A frame
||| adds physical prefix but never consumes an offset. Only a native yield
||| consumes an offset; an empty Finish has no offset to read.
public export
0 l3r48YieldAtOffset :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, finalState : SystemState name key value world error} -> {tape : Transitions first finalState} ->
  {program, rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} -> {offset : Nat} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine nameEq keyEq actor component view tape program startUndo endUndo ->
  L3R48ProgramOffset program offset step rest -> L3R48LocatedYield nameEq keyEq actor tape component view step rest
l3r48YieldAtOffset {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} {step} {startUndo} spine position =
  case spine of
    L3R48SpineFrame _ _ _ _ _ {edge} _ tail => prepend edge (l3r48YieldAtOffset tail position)
    L3R48SpineYield _ _ _ _ _ {edge} {tail} native next => case position of
      L3R48OffsetHere => MkL3R48LocatedYield
        (MkLocatedActionOccurrence _ _ NoTransitions edge tail (cong transitionAction (nativeEdgeExact native)) Refl) startUndo native
      L3R48OffsetThere later => prepend edge (l3r48YieldAtOffset next later)
    L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ _ => case position of _ impossible
    L3R48SpineDone _ _ _ _ _ _ _ _ => case position of _ impossible
  where
    0 prepend : {a, b, last : SystemState name key value world error} -> {suffix : Transitions b last} ->
      (physical : Transition a b) -> L3R48LocatedYield nameEq keyEq actor suffix component view step rest ->
      L3R48LocatedYield nameEq keyEq actor (MoreTransitions physical suffix) component view step rest
    prepend physical (MkL3R48LocatedYield (MkLocatedActionOccurrence before afterState priorTape edge suffix exact split) prior native) =
      MkL3R48LocatedYield (MkLocatedActionOccurrence before afterState (MoreTransitions physical priorTape) edge suffix
        exact (cong (MoreTransitions physical) split)) prior native
