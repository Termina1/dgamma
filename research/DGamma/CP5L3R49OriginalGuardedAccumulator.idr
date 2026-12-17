module DGamma.CP5L3R49OriginalGuardedAccumulator

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R47OrdinaryAccumulatorField
import DGamma.CP5L3R48OriginalStageComparisonObligation
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R49OriginalAccumulatorAgreement
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply the exact guarded R47 field on the actual mapped Active rows
||| of C14; C16 remains a caller-supplied comparison, not a CP3 premise.
public export
0 l3r49OriginalGuardedAccumulator :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  L3R48OriginalStageComparisonObligation pair ->
  L3R47OrdinaryAccumulatorField
    (MkFiber component parentL bitL tableL (Active undoL viewL))
    (MkFiber component (peerUndoParent pair) (peerUndoBit pair) (peerUndoTable pair) (Active (peerStoredUndo pair) (peerUndoView pair))) Refl
l3r49OriginalGuardedAccumulator pair compareStage _ _ _ _ Refl Refl =
  l3r49OriginalAccumulatorAgreement pair compareStage
