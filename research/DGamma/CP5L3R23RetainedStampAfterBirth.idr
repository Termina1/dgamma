module DGamma.CP5L3R23RetainedStampAfterBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP5L3R22RetainedCut
import Decidable.Equality

%default total
%unbound_implicits off

||| The event's child stamp is live immediately after the retained insertion,
||| with the same environment update as the generation-only scan.
public export
0 l3r23RetainedStampAfterBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {whole : Transitions initial finalState} ->
  {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut nameEq whole event) ->
  lookupCurrentGeneration @{nameEq} (eventChild event)
    (advanceGenerationEnvironment @{nameEq} (birthOrdinal cut) (transitionAction (birthEdge cut))
      (indexedLiveGenerations (birthIndex cut))) = Just (eventChildGeneration event)
l3r23RetainedStampAfterBirth {nameEq} {event}
  (MkL3R22RetainedCut site (MkRegistrationIndexState live activations counts deleted)
    before afterState edge rest scanned action indexed retained) =
      rewrite action in
        trans (lookupPutCurrentSelf nameEq (eventChild event) (MkRegistrationGeneration (eventChild event) site) live)
          (cong Just (sym (cong eventChildGeneration indexed)))
