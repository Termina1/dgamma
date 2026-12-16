module DGamma.CP5L3R64CompareOriginalSelections

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ReadOriginalUndoPair
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61Run
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64CompareActiveSelections
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the mapped Active pair under the original R43 capital, then
||| compare its two defined selected subruns. The peer component and
||| matching program positions are outputs of prior readers, not inputs.
public export
0 l3r64CompareOriginalSelections :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  (alignedL : AlignedTransitions name key world error value nameEq keyEq tapeL) ->
  (alignedR : AlignedTransitions name key world error value nameEq keyEq tapeR) ->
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
  {lettersL, selectedL, complementL : List (L3R61Forward tapeL)} ->
  {lettersR, selectedR, complementR : List (L3R61Forward tapeR)} ->
  L3R62Inventory nameEq keyEq tapeL tapeL lettersL -> L3R62Inventory nameEq keyEq tapeR tapeR lettersR ->
  L3R61Partition actor lettersL selectedL complementL ->
  L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) lettersR selectedR complementR ->
  (inL, inR, outL, outR : EffectState name key value world) ->
  L3R61Run tapeL selectedL inL outL -> L3R61Run tapeR selectedR inR outR ->
  effectAmbient inL = effectAmbient inR ->
  bindings (effectTables inL actor) = bindings (effectTables inR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL **
    (effectAmbient outL = effectAmbient outR,
     bindings (effectTables outL actor) = bindings (effectTables outR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)),
     (watcher : name) -> (0 apart : Not (watcher = actor)) -> bindings (effectTables outL watcher) = bindings (effectTables inL watcher),
     (watcher : name) -> (0 apart : Not (watcher = renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
       bindings (effectTables outR watcher) = bindings (effectTables inR watcher)))
l3r64CompareOriginalSelections inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
    noFailureL noFailureR totalL totalR independentL actor component parentL bitL tableL undoL viewL actual
    inventoryL inventoryR partL partR inL inR outL outR runL runR ambient rows =
  case l3r48ReadOriginalUndoPair inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty
      quietL quietR noFailureL noFailureR totalL totalR actor component parentL bitL tableL undoL viewL actual of
    pair => (pair ** l3r64CompareActiveSelections actor pair empty alignedL alignedR independentL
      inventoryL inventoryR partL partR inL inR outL outR runL runR ambient rows)
