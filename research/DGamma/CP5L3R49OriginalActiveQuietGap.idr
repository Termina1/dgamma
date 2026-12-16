module DGamma.CP5L3R49OriginalActiveQuietGap

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R45OrdinaryQuietGap
import DGamma.CP5L3R45QuietLifeFields
import DGamma.CP5L3R47OriginalQuietGapFactor
import DGamma.CP5L3R48OriginalStageComparisonObligation
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R49OriginalGuardedAccumulator
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the conditional guarded accumulator proof with R47's original
||| target/provider proof. This is the ordinary quiet gap for this specific
||| pair of mapped Active rows, not either full endpoint equivalence.
public export
0 l3r49OriginalActiveQuietGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL -> AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  {actor : name} -> {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  L3R48OriginalStageComparisonObligation pair ->
  L3R45OrdinaryQuietGap nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR
    (MkFiber component parentL bitL tableL (Active undoL viewL))
    (MkFiber component (peerUndoParent pair) (peerUndoBit pair) (peerUndoTable pair) (Active (peerStoredUndo pair) (peerUndoView pair))) Refl
l3r49OriginalActiveQuietGap {actor} {component} {parentL} {bitL} {tableL} {undoL} {viewL}
    inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty quietL quietR noFailureL noFailureR
    totalL totalR pair compareStage =
  fst (l3r47OriginalQuietGapFactor inputs demand protocol alignedL alignedR disciplineL disciplineR
    wellFormed empty quietL quietR noFailureL noFailureR totalL totalR actor
    (MkFiber component parentL bitL tableL (Active undoL viewL))
    (MkFiber component (peerUndoParent pair) (peerUndoBit pair) (peerUndoTable pair) (Active (peerStoredUndo pair) (peerUndoView pair)))
    (originalUndoLookup (leftOriginalUndo pair)) (originalUndoLookup (rightOriginalUndo pair)) (undoPairRetirement pair) Refl)
    (l3r49OriginalGuardedAccumulator pair compareStage)
