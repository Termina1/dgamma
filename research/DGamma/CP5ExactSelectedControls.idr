module DGamma.CP5ExactSelectedControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactSelectedEffects
import DGamma.CP5L3R47OrdinaryAccumulatorField
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5SelectedStructuralControls
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Full same-name Eq. (53) controls on the actual two checked endpoints.
||| For an Active pair with the same component, its literal program and
||| actual capture blocks give pointwise saved inverse agreement via (19).
||| Γ is not restricted to reached arguments, and the world is unrestricted.
export
0 exactSelectedEndpointControls :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (ids : NativeCandidateIDs ne ke left right) -> UniqueRawNameInsertions name key world error value ne ke left ->
  (0 empty : bindings (registry initial) = []) -> registryWellFormed @{ne} @{ke} initial = True ->
  cursorWordSafe (physicalWordL ids) = True -> cursorWordSafe (physicalWordR ids) = True ->
  quiet @{ne} @{ke} finalL = True -> quiet @{ne} @{ke} finalR = True ->
  noFailedFibers finalL = True -> noFailedFibers finalR = True ->
  TraceComponentsTotal ne ke left -> TraceComponentsTotal ne ke right ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  ExactSelectedRealization ml mr -> ExactPairedUndo identityNameBijection ml mr ->
  ControlEquivalent name key world error value ne finalL finalR
exactSelectedEndpointControls {name} {key} {world} {error} {value} {ne} {ke} {finalL} {finalR} {left} {right}
    ids unique empty wf safeL safeR quietL quietR goodL goodR totalL totalR ml mr model inverse =
  case exactOriginalInventory ne ke left empty alignedL ml (selectedObservationL model) (selectedLawsL model) of
    (_ ** (invL, _)) => case exactOriginalInventory ne ke right empty alignedR mr (selectedObservationR model) (selectedLawsR model) of
      (_ ** (invR, _)) => MkControlEquivalent (selectedControlsWith ids unique empty wf safeL safeR quietL quietR
        goodL goodR totalL totalR (compare invL invR))
  where
    0 alignedL : AlignedTransitions name key world error value ne ke left
    alignedL = wordAligned (physicalWordL ids)

    0 alignedR : AlignedTransitions name key world error value ne ke right
    alignedR = wordAligned (physicalWordR ids)

    0 compare : {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
      L3R62Inventory ne ke left left wl -> L3R62Inventory ne ke right right wr ->
      (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry finalL) = Just cellL -> lookupFiber @{ne} actor (registry finalR) = Just cellR ->
      (componentEq : fiberComponent cellL = fiberComponent cellR) -> L3R47OrdinaryAccumulatorField cellL cellR componentEq
    compare invL invR actor (MkFiber component pl bl tl lifeL) (MkFiber _ pr br tr lifeR) atL atR Refl =
      \ul, ur, vl, vr, activeL, activeR => case activeL of
        Refl => case activeR of
          Refl => exactRetainedAccumulator identityNameBijection ml mr (selectedLawsL model) (selectedLawsR model)
            (sameSelectedCursor model) inverse (sameSelectedOrigin model) empty alignedL alignedR invL invR actor atL atR
