module DGamma.CP5L3R64OriginalProjectedBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R63OriginalRetainedRun
import DGamma.CP5L3R64CompareGroupedOriginals
import DGamma.CP5L3R64GroupedOriginal
import DGamma.CP5L3R64GroupOriginal
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R64OriginMappedCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce both actual retained runs, and compare one selected Active
||| actor's block in common order from the original projected origin.
||| The output keeps both literal complements, their defined runs, and
||| their endpoint bridges; it does not compare the two final images.
public export
0 l3r64OriginalProjectedBlock :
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
  TraceIndependent name key world error value keyEq tapeL -> TraceIndependent name key world error value keyEq tapeR ->
  (actor : name) -> (component : Component key value world error) -> (parentL : Parent name) -> (bitL : Bool) ->
  (tableL : OwnedTable key value (componentProvisions component)) ->
  (undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (viewL : View name (dependencies (componentDependencies component))) ->
  (0 actual : lookupFiber @{nameEq} actor (registry endL) = Just (MkFiber component parentL bitL tableL (Active undoL viewL))) ->
  (left : L3R64GroupedOriginal nameEq keyEq tapeL actor (projectEffectState @{nameEq} initial) **
   right : L3R64GroupedOriginal nameEq keyEq tapeR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
     (projectEffectState @{nameEq} initial) **
   (L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL,
    L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) (groupCut left) (groupCut right)))
l3r64OriginalProjectedBlock {nameEq} {keyEq} {initial} {tapeL} {tapeR} inputs demand protocol alignedL alignedR disciplineL disciplineR
    valid empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor component parentL bitL tableL undoL viewL actual =
  case l3r63OriginalRetainedRun nameEq keyEq tapeL empty alignedL independentL of
    (_ ** _ ** (inventoryL, runsL, bridgeL)) => case l3r63OriginalRetainedRun nameEq keyEq tapeR empty alignedR independentR of
      (_ ** _ ** (inventoryR, runsR, bridgeR)) => compare
        (l3r64GroupOriginal nameEq keyEq actor independentL inventoryL runsL bridgeL)
        (l3r64GroupOriginal nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
          independentR inventoryR runsR bridgeR)
  where
    0 compare :
      (left : L3R64GroupedOriginal nameEq keyEq tapeL actor (projectEffectState @{nameEq} initial)) ->
      (right : L3R64GroupedOriginal nameEq keyEq tapeR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (projectEffectState @{nameEq} initial)) ->
      (leftResult : L3R64GroupedOriginal nameEq keyEq tapeL actor (projectEffectState @{nameEq} initial) **
       rightResult : L3R64GroupedOriginal nameEq keyEq tapeR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
         (projectEffectState @{nameEq} initial) **
       (L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL,
        L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) (groupCut leftResult) (groupCut rightResult)))
    compare left right =
      case l3r64CompareGroupedOriginals inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
          noFailureL noFailureR totalL totalR independentL actor component parentL bitL tableL undoL viewL actual left right
          (l3r64OriginMappedCut nameEq (currentNameBijection (endpointRenaming inputs)) initial empty) of
        (pair ** cut) => (left ** right ** (pair, cut))
