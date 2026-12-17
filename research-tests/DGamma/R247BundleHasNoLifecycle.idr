module DGamma.R247BundleHasNoLifecycle

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Regardless of its actual root roster, an ordered attachment contains
||| no lifecycle cells. In particular a foreign Begin cannot be skipped
||| in order to annex controls after the neighbor to an original bundle.
public export
0 r247BundleHasNoLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {coreStart, coreEnd, start, end, before, afterState : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} -> {roots : List name} ->
  {tail : Transitions start end} -> {hit : Transition before afterState} ->
  OrderedForcedRootBundle nameEq owner core roots tail -> OccursIn hit tail ->
  isLifecycleAction (transitionAction hit) = False
r247BundleHasNoLifecycle (ForcedBundleInsert _ _ _ _ label _ _) OccursHere = cong isLifecycleAction label
r247BundleHasNoLifecycle (ForcedBundleRetire _ _ _ _ _ _ _ label _) OccursHere = cong isLifecycleAction label
r247BundleHasNoLifecycle (ForcedBundleRemove _ _ _ _ _ _ _ label _) OccursHere = cong isLifecycleAction label
r247BundleHasNoLifecycle (ForcedBundleInsert _ _ _ _ _ _ rest) (OccursLater there) = r247BundleHasNoLifecycle rest there
r247BundleHasNoLifecycle (ForcedBundleRetire _ _ _ _ _ _ _ _ rest) (OccursLater there) = r247BundleHasNoLifecycle rest there
r247BundleHasNoLifecycle (ForcedBundleRemove _ _ _ _ _ _ _ _ rest) (OccursLater there) = r247BundleHasNoLifecycle rest there
