module DGamma.CP5L3R14DecideRecoveryActor

import Decidable.Equality

%default total
%unbound_implicits off

public export
l3r14DecideRecoveryActor : {name : Type} ->
  (nameEq : DecEq name) -> (actor : Maybe name) -> (parent : name) -> Dec (actor = Just parent)
l3r14DecideRecoveryActor nameEq Nothing parent = No (\eq => case eq of Refl impossible)
l3r14DecideRecoveryActor nameEq (Just actor) parent = case decEq @{nameEq} actor parent of
  Yes matches => Yes (cong Just matches)
  No different => No (\eq => different (case eq of Refl => Refl))
