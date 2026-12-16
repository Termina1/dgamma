module DGamma.CP5L3R59OriginalOrderedEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R59OriginalControls
import DGamma.CP5L3R59OriginalOrdinaryEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of ordered projected entries for every original name under
||| the supplied map. Absence and a certified vestigial row both project
||| to empty entries, but the control proof still distinguishes them.
public export
0 l3r59OriginalOrderedEntries :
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
  (actor : name) ->
  bindings (effectTables (projectEffectState @{nameEq} endL) actor) =
  bindings (effectTables (projectEffectState @{nameEq} endR) (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
l3r59OriginalOrderedEntries {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR}
    inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
    quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor =
  case endpointFiberDisposition (l3r59OriginalControls inputs demand protocol alignedL alignedR disciplineL disciplineR
      wellFormed empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor) of
    Left related => compareObserved (lookupFiber @{nameEq} actor (registry endL)) Refl
      (lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR)) Refl related
    Right (Left (inertL, absentR)) => trans (inertEntries endL actor inertL)
      (sym (missingEntries endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor) absentR))
    Right (Right (Left (absentL, inertR))) => trans (missingEntries endL actor absentL)
      (sym (inertEntries endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor) inertR))
    Right (Right (Right (inertL, inertR))) => trans (inertEntries endL actor inertL)
      (sym (inertEntries endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor) inertR))
  where
    0 missingEntries : (state : SystemState name key value world error) -> (selected : name) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry state) = Nothing ->
      bindings (effectTables (projectEffectState {name} {key} {value} {world} {error} @{nameEq} state) selected) = []
    missingEntries state selected absent = rewrite absent in Refl

    0 inertEntries : (state : SystemState name key value world error) -> (selected : name) ->
      {live : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
      VestigialEndpointGeneration name key world error value nameEq keyEq live deleted selected state ->
      bindings (effectTables (projectEffectState {name} {key} {value} {world} {error} @{nameEq} state) selected) = []
    inertEntries state selected inert = trans
      (cong bindings (projectedActorTable nameEq selected state (vestigialFiber inert) (vestigialFiberPresent inert)))
      (vestigialInstalledKeysEmpty inert)

    0 compareObserved :
      (left : Maybe (Fiber name key value world error)) -> lookupFiber @{nameEq} actor (registry endL) = left ->
      (right : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = right ->
      MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs)) left right ->
      bindings (effectTables (projectEffectState @{nameEq} endL) actor) =
      bindings (effectTables (projectEffectState @{nameEq} endR) (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
    compareObserved Nothing absentL Nothing absentR RenamedAbsent = trans (missingEntries endL actor absentL)
      (sym (missingEntries endR (renameForward (currentNameBijection (endpointRenaming inputs)) actor) absentR))
    compareObserved (Just _) foundL (Just _) foundR (RenamedPresent related) =
      l3r59OriginalOrdinaryEntries inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
        quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor foundL foundR related
