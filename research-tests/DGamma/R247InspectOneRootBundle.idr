module DGamma.R247InspectOneRootBundle

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R247FindNativeChildRelease
import DGamma.R247InspectRootControls
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a native one-birth bundle. The only history starts EMPTY and
||| changes to [root] because of the actual first insertion. The shared-key
||| reason is read from the given native core, not the original attachment.
||| Contiguity between core and bundle is a separate caller obligation.
public export
0 r247InspectOneRootBundle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, root : name) ->
  (component : Component key value world error) ->
  {first, coreEnd, beforeRoot, afterRoot, end : SystemState name key value world error} ->
  (core : Transitions first coreEnd) ->
  (birth : Transition beforeRoot afterRoot) -> (afterBirth : Transitions afterRoot end) ->
  transitionAction birth = OInsert root Root component ->
  Maybe (AttachedRelease name key world error value nameEq owner core component,
    OrderedForcedRootBundle nameEq owner core [] (MoreTransitions birth afterBirth))
r247InspectOneRootBundle nameEq keyEq owner root component core birth afterBirth label =
  case r247FindNativeChildRelease nameEq keyEq owner component core of
    Nothing => Nothing
    Just release => case r247InspectRootControls nameEq {owner} {core} [root] afterBirth of
      Nothing => Nothing
      Just tail => Just (release, ForcedBundleInsert root component birth afterBirth label (KeyReleased release) tail)
