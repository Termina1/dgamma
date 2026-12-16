module DGamma.CP5L3R42ForwardRootStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R42OriginalRootSlots
import DGamma.CP5L3R42RootPeerFromProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the right peer through the actual matched root slots and then use
||| the input's fixed-root law, on the very cell supplied by the query.
public export
0 l3r42ForwardRootStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry endL) = Just cell -> fiberParent cell = Root ->
  L3R41StaticDisposition inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
l3r42ForwardRootStatic {name} {key} {world} {error} {value} {nameEq} {endL} {endR}
    inputs empty alignedL alignedR actor cell found root =
  case l3r42OriginalRootSlots (sameExternalInputs inputs) actor empty alignedL alignedR of
    (readL, readR) => case l3r42RootPeerFromProjection nameEq endL endR actor cell found root (trans readR (sym readL)) of
      (peer ** (atSame, peerRoot, component, bit)) => MkL3R41StaticDisposition (Left (cell ** peer **
        (found, replace {p = \at => lookupFiber {name} {key} {value} {world} {error} @{nameEq} at (registry endR) = Just peer}
          (sym (leftLiveRootFixed (endpointRenaming inputs) actor cell found root)) atSame,
         sym component, relate root peerRoot, sym bit)))
  where
    0 relate : {a, b : Parent name} -> a = Root -> b = Root ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) a b
    relate Refl Refl = RootsRelated
