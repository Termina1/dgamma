module DGamma.CP5L3R6ScannerDiscardHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5RegistrationParentBirthSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the discard arm's actual event and its own licensed activation
||| parent birth. This uses the scanner's checked prefix, not a match.
export
0 l3r6ScannerDiscardHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState, start, middle, end : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> (ordinal : Nat) ->
  (index : RegistrationIndexState name) -> (child, parent : name) ->
  (component : Component key value world error) ->
  (step : Transition start middle) -> (rest : Transitions middle end) ->
  (0 actionExact : transitionAction step = OInsert child (ChildOf parent) component) ->
  (0 discarded : DeletedClosingRegistration (registrationEventAt @{nameEq} ordinal index child parent component) rest) ->
  (0 births : RegistrationIndexBirths name key world error value whole index) ->
  L3R6ScannerDiscardOrigin name key world error value nameEq whole ordinal
    (MoreTransitions step rest) (MkRegistrationGeneration child ordinal)
l3r6ScannerDiscardHead {name} {key} {world} {error} {value} nameEq whole ordinal
  (MkRegistrationIndexState live activations counts deleted) child parent component step rest actionExact discarded births =
    MkL3R6ScannerDiscardOrigin child parent component
      (MkLocatedActionOccurrence _ _ NoTransitions step rest actionExact Refl)
      (MkRegistrationIndexState live activations counts deleted)
      (deletedActivation discarded)
      (cong (MkRegistrationGeneration child) (sym (plusZeroRightNeutral ordinal)))
      (replace {p = \at => eventParentActivation
        (registrationEventAt @{nameEq} at (MkRegistrationIndexState live activations counts deleted) child parent component) = Just (deletedActivation discarded)}
        (sym (plusZeroRightNeutral ordinal)) (deletedActivationPresent discarded))
      (deletedParentEpisodeCloses discarded)
      (registrationEventParentBirthHead name key world error value nameEq whole ordinal
        (MkRegistrationIndexState live activations counts deleted) child parent component births
        (deletedActivation discarded) (deletedActivationPresent discarded))
