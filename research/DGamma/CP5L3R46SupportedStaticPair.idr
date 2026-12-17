module DGamma.CP5L3R46SupportedStaticPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R46SupportedEntryUnretired
import Decidable.Equality

%default total
%unbound_implicits off

||| A true left solution bit forces the ordinary branch of the exact static cut.
||| The argument excludes even a vestigial-left/present-right cut without
||| assuming that the right pullback already solves the right equations.
public export
0 l3r46SupportedStaticPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (candidate : name -> Bool) -> SupportSolution @{nameEq} @{keyEq} candidate endL ->
  (actor : name) -> candidate actor = True ->
  L3R41StaticDisposition inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) ->
  (left : Fiber name key value world error ** right : Fiber name key value world error **
    ( lookupFiber @{nameEq} actor (registry endL) = Just left,
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just right,
      fiberComponent left = fiberComponent right ))
l3r46SupportedStaticPair inputs candidate solution actor hit disposition = case staticDisposition disposition of
  Left (left ** right ** (readL, readR, component, _, _)) => (left ** right ** (readL, readR, component))
  Right (Left (absent, _)) => void (noAbsent absent)
  Right (Right (Left (inert, _))) => void (noVestige inert)
  Right (Right (Right (Left (absent, _)))) => void (noAbsent absent)
  Right (Right (Right (Right (inert, _)))) => void (noVestige inert)
  where
    0 noAbsent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry endL) = Nothing -> Void
    noAbsent absent = case trans (sym hit) (trans (solution actor) (rewrite absent in Refl)) of
      Refl impossible

    0 noVestige : VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL -> Void
    noVestige inert = case trans (sym (vestigialRetired inert))
      (l3r46SupportedEntryUnretired nameEq keyEq candidate endL solution actor
        (vestigialFiber inert) (vestigialFiberPresent inert) hit) of
          Refl impossible
