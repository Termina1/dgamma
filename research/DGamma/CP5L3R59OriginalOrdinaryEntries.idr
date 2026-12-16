module DGamma.CP5L3R59OriginalOrdinaryEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R54InactiveEntriesFromEmpty
import DGamma.CP5L3R59OriginalActiveEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate projected ordered entries at an ordinary related pair. At a
||| quiet cut the inactive case reads recovered empty entries on both
||| tapes; the active case reads their actual installed entries.
public export
0 l3r59OriginalOrdinaryEntries :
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
  (actor : name) -> {cellL, cellR : Fiber name key value world error} ->
  lookupFiber @{nameEq} actor (registry endL) = Just cellL ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    (registry endR) = Just cellR ->
  FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cellL cellR ->
  bindings (effectTables (projectEffectState @{nameEq} endL) actor) =
  bindings (effectTables (projectEffectState @{nameEq} endR) (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
l3r59OriginalOrdinaryEntries {name} {key} {world} {error} {value} {nameEq} {keyEq} {tapeL} {tapeR} {endL} {endR}
    inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
    quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor foundL foundR
    (RenamedFibers {component} parentL parentR bitL bitR tableL tableR _ _ _ _ phases) =
  comparePhases phases foundL foundR
  where
    0 comparePhases :
      {lifeL, lifeR : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)} ->
      LifecycleRelatedBy (currentNameBijection (endpointRenaming inputs)) lifeL lifeR ->
      lookupFiber @{nameEq} actor (registry endL) = Just (MkFiber component parentL bitL tableL lifeL) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (registry endR) = Just (MkFiber component parentR bitR tableR lifeR) ->
      bindings (effectTables (projectEffectState @{nameEq} endL) actor) =
      bindings (effectTables (projectEffectState @{nameEq} endR) (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
    comparePhases (RenamedInactive {leftOutcome} {rightOutcome} _) readL readR =
      trans (l3r54InactiveEntriesFromEmpty nameEq keyEq actor tapeL empty alignedL independentL
        (installedAtFound nameEq actor endL (MkFiber component parentL bitL tableL (Inactive leftOutcome)) readL))
        (sym (l3r54InactiveEntriesFromEmpty nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
          tapeR empty alignedR independentR
          (installedAtFound nameEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR
            (MkFiber component parentR bitR tableR (Inactive rightOutcome)) readR)))
    comparePhases (RenamedActive {leftAccumulator} {leftView} _ _) readL _ =
      l3r59OriginalActiveEntries inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
        quietL quietR noFailureL noFailureR totalL totalR independentL independentR
        actor component parentL bitL tableL leftAccumulator leftView readL
    comparePhases (RenamedReloading {leftRemaining} {leftAccumulator} {leftView} _ _ _) readL _ =
      void (uninhabited (quietFiberFromState nameEq keyEq endL quietL actor
        (MkFiber component parentL bitL tableL (Reloading leftRemaining leftAccumulator leftView)) readL))
    comparePhases (RenamedUnloading {leftAccumulator} {leftView} {leftOutcome} _ _ _) readL _ =
      void (uninhabited (quietFiberFromState nameEq keyEq endL quietL actor
        (MkFiber component parentL bitL tableL (Unloading leftAccumulator leftView leftOutcome)) readL))
