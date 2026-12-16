module DGamma.CP5L3R53ReadOwnTableRun

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R53EmptySpineTable
import DGamma.CP5L3R53OwnTableFrame
import DGamma.CP5L3R53OwnTableRun
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Project the exact surviving spine onto its individual forward table
||| computation, reading every callback from its own physical origin.
public export
0 l3r53ReadOwnTableRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine nameEq keyEq actor component view tape program startUndo endUndo ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (startCell, endCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry first) = Just startCell ->
  lookupFiber @{nameEq} actor (registry last) = Just endCell ->
  (capability : DepValues key value (dependencies (componentDependencies component))) ->
  ({cut : SystemState name key value world error} -> (prior : Transitions first cut) -> (following : Transitions cut last) ->
    appendTransitions prior following = tape ->
    resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
      (dependencies (componentDependencies component)) view (registry cut) = Just capability) ->
  L3R53OwnTableRun keyEq component capability program (ownedValues (fiberTable startCell)) (ownedValues (fiberTable endCell))
l3r53ReadOwnTableRun {nameEq} {keyEq} {actor} {component} {program}
    (L3R48SpineFrame _ _ _ _ _ role tail) (AlignedStep action tag paid _ aligned) startCell endCell startFound endFound capability reads =
  case l3r53OwnTableFrame nameEq keyEq actor action tag paid role startCell startFound of
    (next ** (nextFound, same)) => replace
      {p = \input => L3R53OwnTableRun keyEq component capability program input (ownedValues (fiberTable endCell))}
      (sym same)
      (l3r53ReadOwnTableRun tail aligned next endCell nextFound endFound capability (\prior, following, split =>
        reads (MoreTransitions (Fired nameEq keyEq action tag paid) prior) following
          (cong (MoreTransitions (Fired nameEq keyEq action tag paid)) split)))
l3r53ReadOwnTableRun {nameEq} {keyEq} {component} {view} {startUndo}
    (L3R48SpineYield _ _ _ _ _ {first} {step} {program = remaining} native tail)
    (AlignedStep action tag paid residual aligned) startCell endCell startFound endFound capability reads =
  L3R53OwnStep keyEq component capability (worldState first)
    (stageAfter (nativeEvaluation native)) (stageInverse (nativeEvaluation native))
    (trans (cong (\input => runStepEffect step capability
        (MkLocalState (worldState first) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) input)))
      (cong (\cell => ownedValues (fiberTable cell)) (justInjective (trans (sym startFound) (nativeSource native)))))
      (trans (cong (\cap => runStepEffect step cap
          (MkLocalState (worldState first) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues (nativeTable native)))))
        (justInjective (trans (sym (reads NoTransitions (MoreTransitions (Fired nameEq keyEq action tag paid) residual) Refl))
          (stageCapabilityRead (nativeEvaluation native))))) (stageRan (nativeEvaluation native))))
    (case nativeDestination native of
      Left (_, _, dest) => l3r53ReadOwnTableRun tail aligned
        (MkFiber component (nativeParent native) (nativeBit native) (localTable (stageAfter (nativeEvaluation native)))
          (Active (pushLocalUndo @{keyEq} (componentProvisions component) startUndo (stageInverse (nativeEvaluation native))) view))
        endCell dest endFound capability (\prior, following, split =>
          reads (MoreTransitions (Fired nameEq keyEq action tag paid) prior) following
            (cong (MoreTransitions (Fired nameEq keyEq action tag paid)) split))
      Right (_ ** _ ** (_, _, dest)) => l3r53ReadOwnTableRun tail aligned
        (MkFiber component (nativeParent native) (nativeBit native) (localTable (stageAfter (nativeEvaluation native)))
          (Reloading remaining (pushLocalUndo @{keyEq} (componentProvisions component) startUndo (stageInverse (nativeEvaluation native))) view))
        endCell dest endFound capability (\prior, following, split =>
          reads (MoreTransitions (Fired nameEq keyEq action tag paid) prior) following
            (cong (MoreTransitions (Fired nameEq keyEq action tag paid)) split)))
l3r53ReadOwnTableRun {keyEq} {component} whole@(L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ _)
    aligned startCell endCell startFound endFound capability _ =
  replace {p = \result => L3R53OwnTableRun keyEq component capability [] (ownedValues (fiberTable startCell)) result}
    (l3r53EmptySpineTable whole aligned startCell endCell startFound endFound) (L3R53OwnDone keyEq component capability)
l3r53ReadOwnTableRun {keyEq} {component} whole@(L3R48SpineDone _ _ _ _ _ _ _ _)
    aligned startCell endCell startFound endFound capability _ =
  replace {p = \result => L3R53OwnTableRun keyEq component capability [] (ownedValues (fiberTable startCell)) result}
    (l3r53EmptySpineTable whole aligned startCell endCell startFound endFound) (L3R53OwnDone keyEq component capability)
