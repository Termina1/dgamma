module DGamma.CP5L3R58ReadActiveAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ReadOriginalUndoPair
import DGamma.CP5L3R58OriginalActiveAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On a literal Active hit and the existing original capital, derive
||| the mapped Active peer and compare its stored undo and ordered table.
||| No relation about the physical ambients or a uniform callback law.
public export
0 l3r58ReadActiveAgreement :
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
  TraceIndependent name key world error value keyEq tapeL -> TraceIndependent name key world error value keyEq tapeR ->
  (actor : name) -> (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber @{nameEq} actor (registry endL) = Just (MkFiber component parent bit table (Active undo view)) ->
  (pair : L3R48OriginalUndoPair inputs actor component parent bit table undo view **
    (AccumulatorRelated undo (peerStoredUndo pair),
     bindings (ownedValues table) = bindings (ownedValues (peerUndoTable pair))))
l3r58ReadActiveAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
    quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor component parent bit table undo view found =
  publish (l3r48ReadOriginalUndoPair inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
    quietL quietR noFailureL noFailureR totalL totalR actor component parent bit table undo view found)
  where
    0 publish : (native : L3R48OriginalUndoPair inputs actor component parent bit table undo view) ->
      (pair : L3R48OriginalUndoPair inputs actor component parent bit table undo view **
        (AccumulatorRelated undo (peerStoredUndo pair),
         bindings (ownedValues table) = bindings (ownedValues (peerUndoTable pair))))
    publish native = (native ** l3r58OriginalActiveAgreement native independentL independentR empty alignedL alignedR)
