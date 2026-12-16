module DGamma.CP5L3R46OrdinaryClause

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R46DependencyAgreement
import DGamma.CP5L3R46ParentAgreement
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift static component, parent and retirement agreement through the actual
||| support equation for an ordinary pair, not through the ordered solver.
public export
0 l3r46OrdinaryClause :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ((actor : name) -> L3R41StaticDisposition inputs actor
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (candidate : name -> Bool) -> SupportSolution {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate endL ->
  (actor : name) -> (left, right : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just left ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just right ->
  fiberComponent left = fiberComponent right ->
  ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent left) (fiberParent right) ->
  retired left = retired right ->
  supportClause @{nameEq} @{keyEq} candidate actor endL =
  supportClause @{nameEq} @{keyEq} (\at => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) at))
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR
l3r46OrdinaryClause inputs allNames candidate solution actor
    (MkFiber leftDefinition Root leftRetired _ _) (MkFiber rightDefinition Root rightRetired _ _)
    readL readR component RootsRelated bits =
  rewrite readL in rewrite readR in rewrite bits in rewrite component in
  cong (\rest => not rightRetired && rest)
    (l3r46DependencyAgreement inputs allNames candidate solution
      (dependencies (componentDependencies rightDefinition)))
l3r46OrdinaryClause inputs allNames candidate solution actor
    (MkFiber leftDefinition (ChildOf leftParent) leftRetired _ _)
    (MkFiber rightDefinition (ChildOf rightParent) rightRetired _ _)
    readL readR component parents@(ChildrenRelated _) bits =
  rewrite readL in rewrite readR in rewrite bits in rewrite component in
  cong (\rest => not rightRetired && rest)
    (cong2 (\parent, deps => parent && deps)
      (l3r46ParentAgreement (currentNameBijection (endpointRenaming inputs)) candidate
        (ChildOf leftParent) (ChildOf rightParent) parents)
      (l3r46DependencyAgreement inputs allNames candidate solution
        (dependencies (componentDependencies rightDefinition))))
