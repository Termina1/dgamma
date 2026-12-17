module DGamma.R247InspectOwnerCore

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect every native edge of the selected core. Child control ownership
||| comes from each actual pre-state, not the action's target name. Root
||| cells or foreign lifecycle cells refuse this core classifier.
public export
0 r247InspectOwnerCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> Maybe (ActorLifecycleCore nameEq owner trace)
r247InspectOwnerCore nameEq owner NoTransitions = Just CoreLifecycleEnd
r247InspectOwnerCore {name} {key} {world} {error} {value} nameEq owner {first} (MoreTransitions step rest) =
  case r247InspectOwnerCore nameEq owner rest of
    Nothing => Nothing
    Just tail => classify (transitionAction step) Refl tail
  where
    0 life : (action : Action name key value world error) -> transitionAction step = action ->
      isLifecycleAction action = True -> ActorLifecycleCore nameEq owner rest ->
      Maybe (ActorLifecycleCore nameEq owner (MoreTransitions step rest))
    life action exact lifecycle tail = case decEq @{nameEq} (actionOwner action) owner of
      No _ => Nothing
      Yes owned => Just (CoreLifecycleStep step rest (trans (cong isLifecycleAction exact) lifecycle)
        (trans (o19TransitionActorOwner step) (trans (cong actionOwner exact) owned)) tail)

    0 child : (controlled : name) -> (action : Action name key value world error) ->
      (check : (fiber : Fiber name key value world error) ->
        lookupFiber @{nameEq} controlled (registry first) = Just fiber ->
        fiberParent fiber = ChildOf owner -> ActorLifecycleCore nameEq owner (MoreTransitions step rest)) ->
      Maybe (ActorLifecycleCore nameEq owner (MoreTransitions step rest))
    child controlled action check = readRow (lookupFiber @{nameEq} controlled (registry first)) Refl
      where
        0 readRow : (observed : Maybe (Fiber name key value world error)) ->
          lookupFiber @{nameEq} controlled (registry first) = observed ->
          Maybe (ActorLifecycleCore nameEq owner (MoreTransitions step rest))
        readRow Nothing _ = Nothing
        readRow (Just fiber) found = readParent (fiberParent fiber) Refl
          where
            0 readParent : (observed : Parent name) -> fiberParent fiber = observed ->
              Maybe (ActorLifecycleCore nameEq owner (MoreTransitions step rest))
            readParent Root _ = Nothing
            readParent (ChildOf parent) exact = case decEq @{nameEq} parent owner of
              No _ => Nothing
              Yes same => Just (check fiber found (trans exact (cong ChildOf same)))

    0 classify : (action : Action name key value world error) -> transitionAction step = action ->
      ActorLifecycleCore nameEq owner rest -> Maybe (ActorLifecycleCore nameEq owner (MoreTransitions step rest))
    classify (LBegin _) exact tail = life _ exact Refl tail
    classify (LAdvance _) exact tail = life _ exact Refl tail
    classify (LDivert _) exact tail = life _ exact Refl tail
    classify (LLeave _) exact tail = life _ exact Refl tail
    classify (LUnload _) exact tail = life _ exact Refl tail
    classify (OInsert name Root payload) exact tail = Nothing
    classify (OInsert name (ChildOf parent) payload) exact tail = case decEq @{nameEq} parent owner of
      No _ => Nothing
      Yes same => Just (CoreYieldedRegistrationStep step rest
        (trans exact (cong (\p => OInsert name (ChildOf p) payload) same)) tail)
    classify (ORetire controlled) exact tail = child controlled (ORetire controlled)
      (\fiber, found, parent => CoreChildRetireStep step rest controlled fiber found parent exact tail)
    classify (ORemove controlled) exact tail = child controlled (ORemove controlled)
      (\fiber, found, parent => CoreChildRemoveStep step rest controlled fiber found parent exact tail)
