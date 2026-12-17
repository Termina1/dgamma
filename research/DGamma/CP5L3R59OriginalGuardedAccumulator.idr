module DGamma.CP5L3R59OriginalGuardedAccumulator

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R47OrdinaryAccumulatorField
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R58ReadActiveAgreement
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply the guarded accumulator relation for the two actual queried
||| cells. Compare the R58 peer reading with the caller's right lookup.
public export
0 l3r59OriginalGuardedAccumulator :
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
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just cellL ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    (registry endR) = Just cellR ->
  (componentEq : fiberComponent cellL = fiberComponent cellR) ->
  L3R47OrdinaryAccumulatorField cellL cellR componentEq
l3r59OriginalGuardedAccumulator {name} {key} {world} {error} {value} inputs demand protocol alignedL alignedR
    disciplineL disciplineR wellFormed empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor
    (MkFiber component parentL bitL tableL lifeL) (MkFiber _ parentR bitR tableR lifeR) foundL foundR Refl =
  \undoL, undoR, viewL, viewR, activeL, activeR =>
    case activeL of
      Refl => case activeR of
        Refl => case l3r58ReadActiveAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
            quietL quietR noFailureL noFailureR totalL totalR independentL independentR
            actor component parentL bitL tableL undoL viewL foundL of
          (native ** (accumulators, _)) => compare native accumulators parentR bitR tableR undoR viewR
            (injective (trans (sym (originalUndoLookup (rightOriginalUndo native))) foundR))
  where
    0 compare : {uL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {vL : View name (dependencies (componentDependencies component))} -> (native : L3R48OriginalUndoPair inputs actor component parentL bitL tableL uL vL) ->
      AccumulatorRelated uL (peerStoredUndo native) ->
      (p : Parent name) -> (b : Bool) -> (t : OwnedTable key value (componentProvisions component)) ->
      (u : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
      (v : View name (dependencies (componentDependencies component))) ->
      MkFiber component (peerUndoParent native) (peerUndoBit native) (peerUndoTable native) (Active (peerStoredUndo native) (peerUndoView native)) =
        MkFiber {error} component p b t (Active u v) -> AccumulatorRelated uL u
    compare _ accumulators _ _ _ _ _ Refl = accumulators
