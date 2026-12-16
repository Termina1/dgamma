module DGamma.CP5L3R41RootRetirementFromExternal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5RootOrchestrationTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Root retirement is read separately from the original external word.
||| A true bit supplies an authentic root Retire, which is also present
||| in the other original. Global freshness prevents a later rebirth
||| from hiding that retirement at the current fiber.
public export
0 l3r41RootRetirementFromExternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  (tapeL : Transitions initial endL) -> (tapeR : Transitions initial endR) ->
  SameExternalOrchestration nameEq tapeL tapeR -> bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeL ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeR ->
  (actor : name) ->
  (cellL : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cellL -> fiberParent cellL = Root ->
  (cellR : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cellR -> fiberParent cellR = Root ->
  retired cellL = retired cellR
l3r41RootRetirementFromExternal {name} {key} {world} {error} {value} {nameEq} {keyEq}
    tapeL tapeR external empty alignedL alignedR uniqueL uniqueR actor cellL foundL rootL cellR foundR rootR =
  compareBits (retired cellL) (retired cellR) Refl Refl
  where
    0 compareBits : (bitL, bitR : Bool) -> retired cellL = bitL -> retired cellR = bitR -> retired cellL = retired cellR
    compareBits False False left right = trans left (sym right)
    compareBits True True left right = trans left (sym right)
    compareBits True False left right = void
      (nonretiredEndpointRejectsRetirement name key world error value nameEq keyEq tapeR alignedR empty uniqueR actor cellR foundR right
        (rootActionLocated name key world error value nameEq tapeR (ORetire actor)
          (rootActionForward name key world error value nameEq tapeL tapeR external (ORetire actor)
            (rootEndpointRetirementPacket name key world error value nameEq keyEq tapeL alignedL empty uniqueL actor cellL foundL rootL
              (retiredEndpointHasRetirement name key world error value nameEq keyEq tapeL alignedL empty actor cellL foundL left)))))
    compareBits False True left right = void
      (nonretiredEndpointRejectsRetirement name key world error value nameEq keyEq tapeL alignedL empty uniqueL actor cellL foundL left
        (rootActionLocated name key world error value nameEq tapeL (ORetire actor)
          (rootActionBackward name key world error value nameEq tapeL tapeR external (ORetire actor)
            (rootEndpointRetirementPacket name key world error value nameEq keyEq tapeR alignedR empty uniqueR actor cellR foundR rootR
              (retiredEndpointHasRetirement name key world error value nameEq keyEq tapeR alignedR empty actor cellR foundR right)))))
