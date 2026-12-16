module DGamma.CP5L3R64CompareGroupedOriginals

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R64CompareOriginalSelections
import DGamma.CP5L3R64GroupedOriginal
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R64UpdateMappedCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One common-order projected block comparison. Both stable partitions
||| must be on the actual inventory words; the original capital produces
||| the Active peer and each exact complete program selection.
public export
0 l3r64CompareGroupedOriginals :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL -> AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> (0 empty : bindings (registry initial) = []) ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  TraceIndependent name key world error value keyEq tapeL ->
  (actor : name) -> (component : Component key value world error) -> (parentL : Parent name) -> (bitL : Bool) ->
  (tableL : OwnedTable key value (componentProvisions component)) ->
  (undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (viewL : View name (dependencies (componentDependencies component))) ->
  (0 actual : lookupFiber @{nameEq} actor (registry endL) = Just (MkFiber component parentL bitL tableL (Active undoL viewL))) ->
  {sourceL, sourceR : EffectState name key value world} ->
  (left : L3R64GroupedOriginal nameEq keyEq tapeL actor sourceL) ->
  (right : L3R64GroupedOriginal nameEq keyEq tapeR (renameForward (currentNameBijection (endpointRenaming inputs)) actor) sourceR) ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) sourceL sourceR ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL **
    L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) (groupCut left) (groupCut right))
l3r64CompareGroupedOriginals {nameEq} inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
    noFailureL noFailureR totalL totalR independentL actor component parentL bitL tableL undoL viewL actual
    {sourceL} {sourceR} left right prior =
  case l3r64CompareOriginalSelections inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
      noFailureL noFailureR totalL totalR independentL actor component parentL bitL tableL undoL viewL actual
      (groupInventory left) (groupInventory right) (groupPartition left) (groupPartition right)
      sourceL sourceR (groupCut left) (groupCut right) (groupBlockRun left) (groupBlockRun right)
      (cutAmbient prior) (cutRows prior actor) of
    (pair ** (ambient, rows, frameL, frameR)) => (pair **
      l3r64UpdateMappedCut nameEq (currentNameBijection (endpointRenaming inputs)) actor prior ambient rows frameL frameR)
