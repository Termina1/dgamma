module DGamma.CP5L3R22ParentOpening

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22ParentSpan
import Decidable.Equality

%default total
%unbound_implicits off

||| Origin of one actual stored activation at a native cut. The opening is
||| an exact Begin head on the original, at the index's own physical ordinal.
||| Both lookup equations mention the very same stamped parent generation.
public export
record L3R22ParentOpening
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (parent : name) (activation : RegistrationActivation name)
  {initial, current, finalState : SystemState name key value world error}
  (whole : Transitions initial finalState) (rest : Transitions current finalState)
  (index : RegistrationIndexState name) where
  constructor MkL3R22ParentOpening
  markerBefore : SystemState name key value world error
  markerAfter : SystemState name key value world error
  markerIndex : RegistrationIndexState name
  markerEdge : Transition markerBefore markerAfter
  markerTail : Transitions markerAfter finalState
  0 markerPrefix : L3R22IndexPrefix nameEq whole (MoreTransitions markerEdge markerTail)
    (activationBeginOrdinal activation) markerIndex
  0 markerAction : transitionAction markerEdge = LBegin parent
  0 stampAtMarker : lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations markerIndex) =
    Just (activationParentGeneration activation)
  0 markerGap : L3R22ParentSpan parent markerTail rest
  0 stampAtCut : lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations index) =
    Just (activationParentGeneration activation)
