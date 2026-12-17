module DGamma.CP5L3R46TransportSolution

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R46ClauseAgreement
import Decidable.Equality

%default total
%unbound_implicits off

||| Transport any true left solution as a Boolean predicate on the right.
||| This is pointwise fixed-point transport, not support-list equality.
public export
0 l3r46TransportSolution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ((actor : name) -> L3R41StaticDisposition inputs actor
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (candidate : name -> Bool) -> SupportSolution {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate endL ->
  SupportSolution {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (\actor => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)) endR
l3r46TransportSolution inputs allNames candidate solution actor =
  trans (solution (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
    (trans (l3r46ClauseAgreement inputs allNames candidate solution
      (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
      (cong (\at => supportClause @{nameEq} @{keyEq}
        (\seen => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) seen)) at endR)
        (renameRightInverse (currentNameBijection (endpointRenaming inputs)) actor)))
