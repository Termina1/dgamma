module DGamma.CP5L3R46DependencyAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R46ProviderAgreement
import Decidable.Equality

%default total
%unbound_implicits off

||| The two provider predicates agree on the entire literal dependency list.
||| This fold is over the component's keys, not over either registry.
public export
0 l3r46DependencyAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ((actor : name) -> L3R41StaticDisposition inputs actor
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (candidate : name -> Bool) -> SupportSolution {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate endL ->
  (keys : List key) ->
  allList (\wanted => providerFromPredicate {name} {key} {value} {world} {error}
    @{nameEq} @{keyEq} wanted candidate (registryFibers {name} {key} {value} {world} {error} (registry endL))) keys =
  allList (\wanted => providerFromPredicate {name} {key} {value} {world} {error}
    @{nameEq} @{keyEq} wanted (\actor => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
    (registryFibers {name} {key} {value} {world} {error} (registry endR))) keys
l3r46DependencyAgreement inputs allNames candidate solution [] = Refl
l3r46DependencyAgreement inputs allNames candidate solution (wanted :: remaining) =
  rewrite l3r46ProviderAgreement inputs allNames candidate solution wanted in
  rewrite l3r46DependencyAgreement inputs allNames candidate solution remaining in Refl
