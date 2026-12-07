module DGamma.CP5O19ExpandedControlControlSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19AttachedTransportSpike
import DGamma.CP5O19OpeningPropagationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native early Retire at the exact previous foreign lookup. Unlike Remove,
||| Retire neither needs inactivity nor depends on the presence of children.
export
0 o19RetireAtExactSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (controlled : name) ->
  (first : SystemState name key value world error) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} controlled (registry first) = Just fiber ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (ORetire controlled) ORetireTag
o19RetireAtExactSource nameEq keyEq controlled (MkSystemState ambient source) fiber found wellFormed =
  o19CheckObservedRawMove nameEq keyEq (ORetire controlled) ORetireTag (MkSystemState ambient source) wellFormed
    (MkRawActivationMove (MkSystemState ambient (replaceBinding @{nameEq} controlled (retireFiber fiber) source))
      (rewrite found in Refl))
