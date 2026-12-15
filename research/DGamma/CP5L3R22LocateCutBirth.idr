module DGamma.CP5L3R22LocateCutBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22RetainedCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Export the retained birth in the existing native registration-occurrence
||| form. Its full child stamp is proved equal to the physical occurrence.
public export
0 l3r22LocateCutBirth :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut nameEq whole event) ->
  (birth : LocatedGeneratedRegistration (eventChild event) (eventParent event) (eventComponent event) whole **
    ( eventChildGeneration event = MkRegistrationGeneration (eventChild event) (registrationOrdinal birth),
      registrationBefore birth = beforeBirth cut ))
l3r22LocateCutBirth {event}
  (MkL3R22RetainedCut _ (MkRegistrationIndexState _ _ _ _) before afterState edge rest scanned shape indexed retained) =
    case l3r22ReadLivePrefix scanned of
      (prior ** (exact, count, _)) =>
        (MkLocatedGeneratedRegistration before afterState prior edge rest shape exact **
          (trans (cong eventChildGeneration indexed) (cong (MkRegistrationGeneration (eventChild event)) (sym count)), Refl))
