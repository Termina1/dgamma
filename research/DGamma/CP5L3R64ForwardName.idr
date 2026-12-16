module DGamma.CP5L3R64ForwardName

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64AlignedEdge
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of the actual name dictionaries follows from the located
||| Fired edge and original alignment, not equality of episode stamps.
public export
0 l3r64ForwardName :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (label : L3R61Forward whole) -> forwardNameEq label = nameEq
l3r64ForwardName {name} {key} {world} {error} {value} nameEq keyEq {whole} aligned label =
  case l3r64AlignedEdge nameEq keyEq (beforeActionOccurrence (forwardOccurrence label))
      (locatedTransition (forwardOccurrence label)) (afterActionOccurrence (forwardOccurrence label))
      (actionOccurrenceDecomposition (forwardOccurrence label)) aligned of
    (action ** tag ** checked ** edge) => extract label action tag checked edge
  where
    0 firedName : {s, t : SystemState name key value world error} ->
      {nL, nR : DecEq name} -> {kL, kR : DecEq key} ->
      {aL, aR : Action name key value world error} -> {rL, rR : RuleTag} ->
      {0 cL : checkedApplyAction @{nL} @{kL} aL s = Just (rL, t)} ->
      {0 cR : checkedApplyAction @{nR} @{kR} aR s = Just (rR, t)} ->
      Fired {before = s} {afterState = t} nL kL aL rL cL = Fired {before = s} {afterState = t} nR kR aR rR cR -> nL = nR
    firedName Refl = Refl

    0 extract : (letter : L3R61Forward whole) -> (action : Action name key value world error) -> (tag : RuleTag) ->
      (0 check : checkedApplyAction @{nameEq} @{keyEq} action (actionBeforeState (forwardOccurrence letter)) =
        Just (tag, actionAfterState (forwardOccurrence letter))) ->
      (0 edge : locatedTransition (forwardOccurrence letter) =
        Fired {before = actionBeforeState (forwardOccurrence letter)} {afterState = actionAfterState (forwardOccurrence letter)}
          nameEq keyEq action tag check) -> forwardNameEq letter = nameEq
    extract (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Matched _ _ _ _ _ _ _ _ _ native) _) _ _ _ edge =
      firedName (trans (sym (nativeEdgeExact native)) edge)
    extract (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Landing _ _ _ _ _ _ _ _ _ _ nativeEdge) _) _ _ _ edge =
      firedName (trans (sym nativeEdge) edge)
