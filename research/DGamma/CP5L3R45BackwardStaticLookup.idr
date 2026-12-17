module DGamma.CP5L3R45BackwardStaticLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect at the supplied raw preimage, retaining the original orientation
||| of component, parent and bit. Reindex the entire disposition at the true
||| right query using the supplied right inverse, not another correspondence.
public export
0 l3r45BackwardStaticLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  ((selected : name) -> L3R41StaticDisposition inputs selected
    (renameForward (currentNameBijection (endpointRenaming inputs)) selected)) ->
  (peer : Fiber name key value world error **
    ( lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL) = Just peer,
      fiberComponent peer = fiberComponent cell,
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent peer) (fiberParent cell),
      retired peer = retired cell ))
l3r45BackwardStaticLookup inputs actor cell found ordinary allNames = case staticDisposition
  (replace {p = \right => L3R41StaticDisposition inputs
       (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) right}
     (renameRightInverse (currentNameBijection (endpointRenaming inputs)) actor)
     (allNames (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))) of
  Left (left ** right ** (readL, readR, component, parents, bits)) =>
    replace {p = \seen => (peer : Fiber name key value world error **
      ( lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL) = Just peer,
        fiberComponent peer = fiberComponent seen,
        ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent peer) (fiberParent seen),
        retired peer = retired seen ))} (justInjective (trans (sym readR) found)) (left ** (readL, component, parents, bits))
  Right (Left (_, absent)) => void (nothingIsNotJust (trans (sym absent) found))
  Right (Right (Left (_, absent))) => void (nothingIsNotJust (trans (sym absent) found))
  Right (Right (Right (Left (_, inert)))) => void (ordinary inert)
  Right (Right (Right (Right (_, inert)))) => void (ordinary inert)
