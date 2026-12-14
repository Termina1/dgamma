module DGamma.R248CheckNoGeneratedChild

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect each actual checked body cell for a generated registration of
||| the other selected actor. A root birth alone is not that forbidden child.
public export
0 r248CheckNoGeneratedChild :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (forbidden : name) ->
  {initial, end : SystemState name key value world error} -> (body : Transitions initial end) ->
  Maybe (NoGeneratedChild forbidden body)
r248CheckNoGeneratedChild nameEq forbidden NoTransitions = Just NoGeneratedChildEnd
r248CheckNoGeneratedChild {name} {key} {world} {error} {value} nameEq forbidden (MoreTransitions edge rest) =
  case r248CheckNoGeneratedChild nameEq forbidden rest of
    Nothing => Nothing
    Just tail => observed (transitionAction edge) Refl tail
  where
    0 observed : (action : Action name key value world error) -> transitionAction edge = action ->
      NoGeneratedChild forbidden rest -> Maybe (NoGeneratedChild forbidden (MoreTransitions edge rest))
    observed (OInsert child (ChildOf owner) component) exact tail = case decEq @{nameEq} child forbidden of
      Yes same => Nothing
      No different => Just (NoGeneratedChildStep edge rest
        (\parent, payload, claimed => different (cong actionOwner (trans (sym exact) claimed))) tail)
    observed (OInsert _ Root _) exact tail = Just (NoGeneratedChildStep edge rest
      (\parent, payload, claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (ORetire _) exact tail = Just (NoGeneratedChildStep edge rest
      (\parent, payload, claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (ORemove _) exact tail = Just (NoGeneratedChildStep edge rest
      (\parent, payload, claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LBegin _) exact tail = Just (NoGeneratedChildStep edge rest
      (\parent, payload, claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LAdvance _) exact tail = Just (NoGeneratedChildStep edge rest
      (\parent, payload, claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LDivert _) exact tail = Just (NoGeneratedChildStep edge rest
      (\parent, payload, claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LLeave _) exact tail = Just (NoGeneratedChildStep edge rest
      (\parent, payload, claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LUnload _) exact tail = Just (NoGeneratedChildStep edge rest
      (\parent, payload, claimed => case trans (sym exact) claimed of Refl impossible) tail)
