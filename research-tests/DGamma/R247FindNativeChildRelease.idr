module DGamma.R247FindNativeChildRelease

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R247FindSharedProvision
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Search the actual candidate core for a child removal whose own pre-cut
||| lookup and declarations witness a shared-key release. The function can
||| fail; it takes no original release, projected core or copied lookup.
public export
0 r247FindNativeChildRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  (component : Component key value world error) ->
  {first, end : SystemState name key value world error} ->
  (core : Transitions first end) -> Maybe (AttachedRelease name key world error value nameEq owner core component)
r247FindNativeChildRelease nameEq keyEq owner component NoTransitions = Nothing
r247FindNativeChildRelease {name} {key} {world} {error} {value} nameEq keyEq owner component {first} (MoreTransitions edge rest) =
  case atHead (transitionAction edge) Refl of
    Just release => Just release
    Nothing => case r247FindNativeChildRelease nameEq keyEq owner component rest of
      Nothing => Nothing
      Just (MkAttachedRelease child fiber (MkLocatedActionOccurrence b a inside removal suffix label split) found parent shared left right) =>
        Just (MkAttachedRelease child fiber (MkLocatedActionOccurrence b a (MoreTransitions edge inside) removal suffix label
          (cong (MoreTransitions edge) split)) found parent shared left right)
  where
    0 atHead : (observed : Action name key value world error) -> transitionAction edge = observed ->
      Maybe (AttachedRelease name key world error value nameEq owner (MoreTransitions edge rest) component)
    atHead (ORemove child) exact = atRow (lookupFiber @{nameEq} child (registry first)) Refl
      where
        0 atRow : (observed : Maybe (Fiber name key value world error)) -> lookupFiber @{nameEq} child (registry first) = observed ->
          Maybe (AttachedRelease name key world error value nameEq owner (MoreTransitions edge rest) component)
        atRow Nothing missing = Nothing
        atRow (Just fiber) found = atParent (fiberParent fiber) Refl
          where
            0 atParent : (observed : Parent name) -> fiberParent fiber = observed ->
              Maybe (AttachedRelease name key world error value nameEq owner (MoreTransitions edge rest) component)
            atParent Root _ = Nothing
            atParent (ChildOf candidate) parent = case decEq @{nameEq} candidate owner of
              No _ => Nothing
              Yes same => case r247FindSharedProvision keyEq (dependencies (componentProvisions (fiberComponent fiber)))
                  (dependencies (componentProvisions component)) of
                Nothing => Nothing
                Just (shared ** (childMember, rootMember)) => Just (MkAttachedRelease child fiber
                  (MkLocatedActionOccurrence _ _ NoTransitions edge rest exact Refl) found (trans parent (cong ChildOf same))
                  shared childMember rootMember)
    atHead _ _ = Nothing
