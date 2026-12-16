module DGamma.CP5L3R22RetainedStateAtStamp

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R22LocateCutBirth
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22StateAt
import DGamma.CP5L3R22StateAtSplit
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the source of the accepted event from its stamp on its own
||| exact tape. This is a physical-position fact, not event uniqueness.
public export
0 l3r22RetainedStateAtStamp :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut nameEq whole event) ->
  l3r22StateAt (generationBirthOrdinal (eventChildGeneration event)) whole = Just (beforeBirth cut)
l3r22RetainedStateAtStamp {whole} cut = case l3r22LocateCutBirth cut of
  (birth ** (stamp, source)) => trans
    (cong2 l3r22StateAt (cong generationBirthOrdinal stamp) (sym (registrationDecomposition birth)))
    (trans (l3r22StateAtSplit (beforeRegistration birth)
      (MoreTransitions (registrationTransition birth) (afterRegistration birth))) (cong Just source))
