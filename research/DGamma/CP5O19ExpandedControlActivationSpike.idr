module DGamma.CP5O19ExpandedControlActivationSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19AttachedTransportSpike
import DGamma.CP5O19AdvanceObservationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5O20BlockResolverFrameSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| O20 already proves native resolver invariance for Retire (even active)
||| and Remove (native guarded inactivity). Use those laws on the actual
||| checked edge, not a block-wide nondependency premise or supplied view.
export
0 o19ControlResolverFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  {controlled : name} -> (action : Action name key value world error) -> O19LocalControl controlled action ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry afterState) =
    resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before)
o19ControlResolverFrame nameEq keyEq deps {controlled} _ LocalRetire before afterState tag checked =
  o20NativeRetirementResolverFrame nameEq keyEq deps controlled before afterState tag checked
o19ControlResolverFrame nameEq keyEq deps {controlled} _ LocalRemove before afterState tag checked =
  o20NativeRemovalResolverFrame nameEq keyEq deps controlled before afterState tag checked
