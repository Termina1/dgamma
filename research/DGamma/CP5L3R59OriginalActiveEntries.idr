module DGamma.CP5L3R59OriginalActiveEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R58ReadActiveAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift R58's equality of the literal ordered Active rows to the two
||| pointwise effect projections, using only the two actual lookup equations.
public export
0 l3r59OriginalActiveEntries :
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
  bindings (effectTables (projectEffectState @{nameEq} endL) actor) =
  bindings (effectTables (projectEffectState @{nameEq} endR) (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
l3r59OriginalActiveEntries {nameEq} {endL} {endR} inputs demand protocol alignedL alignedR disciplineL disciplineR
    wellFormed empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR
    actor component parent bit table undo view found =
  case l3r58ReadActiveAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
      quietL quietR noFailureL noFailureR totalL totalR independentL independentR
      actor component parent bit table undo view found of
    (native ** (_, sameRows)) => trans
      (cong bindings (projectedActorTable nameEq actor endL (MkFiber component parent bit table (Active undo view)) found))
      (trans sameRows (sym (cong bindings (projectedActorTable nameEq
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR
        (MkFiber component (peerUndoParent native) (peerUndoBit native) (peerUndoTable native)
          (Active (peerStoredUndo native) (peerUndoView native)))
        (originalUndoLookup (rightOriginalUndo native))))))
