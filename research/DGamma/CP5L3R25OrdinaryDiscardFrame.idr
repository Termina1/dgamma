module DGamma.CP5L3R25OrdinaryDiscardFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| The ordinary index update never records a discarded generation.
public export
0 l3r25OrdinaryDiscardFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (site : Nat) -> (index : RegistrationIndexState name) ->
  (op : Action name key value world error) ->
  indexedDeletedGenerations (advanceRegistrationIndex @{nameEq} site op index) =
    indexedDeletedGenerations index
l3r25OrdinaryDiscardFrame _ _ (MkRegistrationIndexState _ _ _ _) (OInsert _ Root _) = Refl
l3r25OrdinaryDiscardFrame _ _ (MkRegistrationIndexState _ _ _ _) (OInsert _ (ChildOf _) _) = Refl
l3r25OrdinaryDiscardFrame _ _ (MkRegistrationIndexState _ _ _ _) (ORetire _) = Refl
l3r25OrdinaryDiscardFrame _ _ (MkRegistrationIndexState _ _ _ _) (ORemove _) = Refl
l3r25OrdinaryDiscardFrame {name} {key} {world} {error} {value} nameEq site
  (MkRegistrationIndexState live activations counts deleted) (LBegin owner) =
    seen (lookupCurrentGeneration @{nameEq} owner live) Refl
  where
    0 seen : (observed : Maybe (RegistrationGeneration name)) ->
      lookupCurrentGeneration @{nameEq} owner live = observed ->
      indexedDeletedGenerations (advanceRegistrationIndex @{nameEq} site
        (the (Action name key value world error) (LBegin owner))
        (MkRegistrationIndexState live activations counts deleted)) = deleted
    seen Nothing exact = rewrite exact in Refl
    seen (Just generation) exact = rewrite exact in Refl
l3r25OrdinaryDiscardFrame _ _ (MkRegistrationIndexState _ _ _ _) (LAdvance _) = Refl
l3r25OrdinaryDiscardFrame _ _ (MkRegistrationIndexState _ _ _ _) (LDivert _) = Refl
l3r25OrdinaryDiscardFrame _ _ (MkRegistrationIndexState _ _ _ _) (LLeave _) = Refl
l3r25OrdinaryDiscardFrame _ _ (MkRegistrationIndexState _ _ _ _) (LUnload _) = Refl
