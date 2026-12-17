module DGamma.CP5ReachedOwnProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R49EmptySpineUndo
import DGamma.CP5L3R53EmptySpineTable
import DGamma.CP5L3R53OwnTableFrame
import DGamma.CP5ReachedAmbient
import DGamma.CP5TrivialAmbient
import DGamma.CP4RecoveryModelTrace
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compute only an owner's table and accumulator at a fixed ambient value
||| and fixed resolved dependencies. The readback below authenticates each
||| application on the physical last activation, with no reordered tape.
export
runQuietProgram :
  {key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (component : Component key value world error) ->
  DepValues key value (dependencies (componentDependencies component)) -> world ->
  List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  CoeffectContext key value ->
  (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  Maybe (CoeffectContext key value,
    LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))
runQuietProgram keyEq component capability ambient [] table undo = Just (table, undo)
runQuietProgram keyEq component capability ambient (step :: rest) table undo =
  case runStepEffect step capability (MkLocalState ambient
    (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) table)) of
    Left _ => Nothing
    Right (output, inverse) => runQuietProgram keyEq component capability ambient rest
      (ownedValues (localTable output)) (pushLocalUndo @{keyEq} (componentProvisions component) undo inverse)

||| Project the exact surviving spine onto its individual forward table
||| computation, reading every callback from its own physical origin.
export
0 readQuietProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine nameEq keyEq actor component view tape program startUndo endUndo ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  TraceNoAmbientWrites tape ->
  (startCell, endCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry first) = Just startCell ->
  lookupFiber @{nameEq} actor (registry last) = Just endCell ->
  (capability : DepValues key value (dependencies (componentDependencies component))) ->
  ({cut : SystemState name key value world error} -> (prior : Transitions first cut) -> (following : Transitions cut last) ->
    appendTransitions prior following = tape ->
    resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
      (dependencies (componentDependencies component)) view (registry cut) = Just capability) ->
  runQuietProgram keyEq component capability (worldState last) program (ownedValues (fiberTable startCell)) startUndo =
    Just (ownedValues (fiberTable endCell), endUndo)
readQuietProgram {nameEq} {keyEq} {actor} {component} {program}
    (L3R48SpineFrame _ _ _ _ _ role tail) (AlignedStep action tag paid _ aligned) silent startCell endCell startFound endFound capability reads =
  case l3r53OwnTableFrame nameEq keyEq actor action tag paid role startCell startFound of
    (next ** (nextFound, same)) => replace
      {p = \input => runQuietProgram keyEq component capability (worldState last) program input startUndo = Just (ownedValues (fiberTable endCell), endUndo)}
      (sym same)
      (readQuietProgram tail aligned (noAmbientWritesUnderEmbedding (\hop, at => OccursLater at) silent) next endCell nextFound endFound capability (\prior, following, split =>
        reads (MoreTransitions (Fired nameEq keyEq action tag paid) prior) following
          (cong (MoreTransitions (Fired nameEq keyEq action tag paid)) split)))
readQuietProgram {nameEq} {keyEq} {component} {view} {startUndo}
    (L3R48SpineYield _ _ _ _ _ {first} {step} {program = remaining} native tail)
    (AlignedStep action tag paid residual aligned) silent startCell endCell startFound endFound capability reads =
  rewrite trans (cong (\ambient => runStepEffect step capability (MkLocalState ambient
         (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues (fiberTable startCell)))))
      (reachedSegmentAmbient (MoreTransitions (Fired nameEq keyEq action tag paid) residual)
        (identityOccurrenceEmbedding _) silent))
    (trans (cong (\input => runStepEffect step capability
        (MkLocalState (worldState first) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) input)))
      (cong (\cell => ownedValues (fiberTable cell)) (justInjective (trans (sym startFound) (nativeSource native)))))
      (trans (cong (\cap => runStepEffect step cap
          (MkLocalState (worldState first) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues (nativeTable native)))))
        (justInjective (trans (sym (reads NoTransitions (MoreTransitions (Fired nameEq keyEq action tag paid) residual) Refl))
          (stageCapabilityRead (nativeEvaluation native))))) (stageRan (nativeEvaluation native)))) in
    (case nativeDestination native of
      Left (_, _, dest) => readQuietProgram tail aligned (noAmbientWritesUnderEmbedding (\hop, at => OccursLater at) silent)
        (MkFiber component (nativeParent native) (nativeBit native) (localTable (stageAfter (nativeEvaluation native)))
          (Active (pushLocalUndo @{keyEq} (componentProvisions component) startUndo (stageInverse (nativeEvaluation native))) view))
        endCell dest endFound capability (\prior, following, split =>
          reads (MoreTransitions (Fired nameEq keyEq action tag paid) prior) following
            (cong (MoreTransitions (Fired nameEq keyEq action tag paid)) split))
      Right (_ ** _ ** (_, _, dest)) => readQuietProgram tail aligned (noAmbientWritesUnderEmbedding (\hop, at => OccursLater at) silent)
        (MkFiber component (nativeParent native) (nativeBit native) (localTable (stageAfter (nativeEvaluation native)))
          (Reloading remaining (pushLocalUndo @{keyEq} (componentProvisions component) startUndo (stageInverse (nativeEvaluation native))) view))
        endCell dest endFound capability (\prior, following, split =>
          reads (MoreTransitions (Fired nameEq keyEq action tag paid) prior) following
            (cong (MoreTransitions (Fired nameEq keyEq action tag paid)) split)))
readQuietProgram {keyEq} {component} whole@(L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ _)
    aligned silent startCell endCell startFound endFound capability _ =
  cong Just (cong2 (,) (l3r53EmptySpineTable whole aligned startCell endCell startFound endFound)
    (l3r49EmptySpineUndo whole))
readQuietProgram {keyEq} {component} whole@(L3R48SpineDone _ _ _ _ _ _ _ _)
    aligned silent startCell endCell startFound endFound capability _ =
  cong Just (cong2 (,) (l3r53EmptySpineTable whole aligned startCell endCell startFound endFound)
    (l3r49EmptySpineUndo whole))
