module DGamma.CP5L3R59ExactRenamedTables

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R59OriginalOrderedEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The exact pointwise table field of CP3's endpoint relation, at the
||| original two endpoints and the supplied original current bijection.
||| No equality of ambient states is proved here.
public export
0 l3r59ExactRenamedTables :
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
  (actor : name) -> (wanted : key) ->
  lookupBinding @{keyEq} wanted (effectTables (projectEffectState @{nameEq} endL) actor) =
  lookupBinding @{keyEq} wanted (effectTables (projectEffectState @{nameEq} endR)
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
l3r59ExactRenamedTables {key} {value} {nameEq} {keyEq} {endL} {endR} inputs demand protocol alignedL alignedR disciplineL disciplineR
    wellFormed empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor wanted =
  sameLookup (effectTables (projectEffectState @{nameEq} endL) actor)
    (effectTables (projectEffectState @{nameEq} endR) (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
    (l3r59OriginalOrderedEntries inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
      quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor)
  where
    0 sameLookup : (source, target : CoeffectContext key value) -> bindings source = bindings target ->
      lookupBinding @{keyEq} wanted source = lookupBinding @{keyEq} wanted target
    sameLookup (MkCoeffectContext entriesL _) (MkCoeffectContext entriesR _) rows =
      cong (lookupEntries @{keyEq} wanted) rows
