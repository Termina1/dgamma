module DGamma.R248CheckNoParentUnload

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a native suffix for this precise parent's Unload. A retired or
||| physically removed child need not have belonged to a closing parent.
public export
0 r248CheckNoParentUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (parent : name) ->
  {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) -> Maybe (NoParentUnload parent tape)
r248CheckNoParentUnload nameEq parent NoTransitions = Just NoParentUnloadEnd
r248CheckNoParentUnload {name} {key} {world} {error} {value} nameEq parent (MoreTransitions edge rest) =
  case r248CheckNoParentUnload nameEq parent rest of
    Nothing => Nothing
    Just tail => observed (transitionAction edge) Refl tail
  where
    0 observed : (action : Action name key value world error) -> transitionAction edge = action ->
      NoParentUnload parent rest -> Maybe (NoParentUnload parent (MoreTransitions edge rest))
    observed (LUnload acting) exact tail = case decEq @{nameEq} acting parent of
      Yes same => Nothing
      No different => Just (NoParentUnloadStep edge rest (\claimed => different (cong actionOwner (trans (sym exact) claimed))) tail)
    observed (OInsert _ _ _) exact tail = Just (NoParentUnloadStep edge rest
      (\claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (ORetire _) exact tail = Just (NoParentUnloadStep edge rest
      (\claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (ORemove _) exact tail = Just (NoParentUnloadStep edge rest
      (\claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LBegin _) exact tail = Just (NoParentUnloadStep edge rest
      (\claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LAdvance _) exact tail = Just (NoParentUnloadStep edge rest
      (\claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LDivert _) exact tail = Just (NoParentUnloadStep edge rest
      (\claimed => case trans (sym exact) claimed of Refl impossible) tail)
    observed (LLeave _) exact tail = Just (NoParentUnloadStep edge rest
      (\claimed => case trans (sym exact) claimed of Refl impossible) tail)
