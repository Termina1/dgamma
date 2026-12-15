module DGamma.R273FreshBundleReasons

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R247FindNativeChildRelease
import DGamma.R273CheckNativeRootControl

%default total
%unbound_implicits off

||| Try a fresh native shared-key release for every birth on the exact
||| enlarged core. This deliberately does not infer a barrier reason
||| just because the history is nonempty or reuse a source selection.
public export
0 r273FreshBundleReasons : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, coreEnd, before, end : SystemState name key value world error} -> (core : Transitions first coreEnd) ->
  (roots : List name) -> (tape : Transitions before end) -> Maybe (OrderedForcedRootBundle nameEq owner core roots tape)
r273FreshBundleReasons nameEq keyEq owner core roots NoTransitions = Just ForcedBundleEnd
r273FreshBundleReasons {name} {key} {world} {error} {value} nameEq keyEq owner core roots (MoreTransitions edge rest) =
  classify (transitionAction edge) Refl
  where
    0 classify : (observed : Action name key value world error) -> transitionAction edge = observed ->
      Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
    classify (OInsert root Root component) exact = case r247FindNativeChildRelease nameEq keyEq owner component core of
      Nothing => Nothing
      Just release => case r273FreshBundleReasons nameEq keyEq owner core (root :: roots) rest of
        Nothing => Nothing
        Just later => Just (ForcedBundleInsert root component edge rest exact (KeyReleased release) later)
    classify _ _ = case r273FreshBundleReasons nameEq keyEq owner core roots rest of
      Nothing => Nothing
      Just later => r273CheckNativeRootControl nameEq roots edge rest later
