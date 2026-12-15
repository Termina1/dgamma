module DGamma.CP5L3R45ForwardStaticLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a supplied static disposition at a present, nonvestigial left row.
||| The chosen ordinary branch need not be disjoint from vestigiality in
||| general. Only the alternatives for this specific query are excluded.
public export
0 l3r45ForwardStaticLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  L3R41StaticDisposition inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) ->
  (peer : Fiber name key value world error **
    ( lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer,
      fiberComponent cell = fiberComponent peer,
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cell) (fiberParent peer),
      retired cell = retired peer ))
l3r45ForwardStaticLookup inputs actor cell found ordinary disposition = case staticDisposition disposition of
  Left (left ** right ** (readL, readR, component, parents, bits)) =>
    replace {p = \seen => (peer : Fiber name key value world error **
      ( lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer,
        fiberComponent seen = fiberComponent peer,
        ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent seen) (fiberParent peer),
        retired seen = retired peer ))} (justInjective (trans (sym readL) found)) (right ** (readR, component, parents, bits))
  Right (Left (absent, _)) => void (nothingIsNotJust (trans (sym absent) found))
  Right (Right (Left (inert, _))) => void (ordinary inert)
  Right (Right (Right (Left (absent, _)))) => void (nothingIsNotJust (trans (sym absent) found))
  Right (Right (Right (Right (inert, _)))) => void (ordinary inert)
