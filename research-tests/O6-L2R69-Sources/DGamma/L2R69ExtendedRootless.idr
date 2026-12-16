module DGamma.L2R69ExtendedRootless

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R66RootBirthNames
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the legacy extended core is rootless. The production grammar's
||| attached suffix is not coerced into this rootless classification.
export
0 extendedRootless : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {selected : name} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (0 grammar : ActorLifecycleOnlyExtended ne selected run) -> rootBirthNames run = []
extendedRootless ExtendedLifecycleEnd = Refl
extendedRootless (ExtendedLifecycleStep (Fired _ _ action _ _) rest life owner later) =
  case action of
    OInsert _ Root _ => absurd life
    OInsert _ (ChildOf _) _ => extendedRootless later
    ORetire _ => extendedRootless later
    ORemove _ => extendedRootless later
    LBegin _ => extendedRootless later
    LAdvance _ => extendedRootless later
    LDivert _ => extendedRootless later
    LLeave _ => extendedRootless later
    LUnload _ => extendedRootless later
extendedRootless (ExtendedYieldedRegistrationStep (Fired _ _ _ _ _) rest yielded later) =
  case yielded of Refl => extendedRootless later
extendedRootless (ExtendedChildRetireStep (Fired _ _ _ _ _) rest child fiber found parent label later) =
  case label of Refl => extendedRootless later
extendedRootless (ExtendedChildRemoveStep (Fired _ _ _ _ _) rest child fiber found parent label later) =
  case label of Refl => extendedRootless later
