module DGamma.L2R72OwnedCoreNoExternal

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R70ChildControlInternal
import DGamma.L2R70LifecycleInternal

%default total
%unbound_implicits off

||| Classify one actual core. The two child controls use the lookup in
||| this core's own source state; a lifecycle label or ChildOf insert is
||| internal directly. Apply separately to the old and restored core.
export
0 ownedCoreNoExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> {actor : name} -> ActorLifecycleOnlyExtended ne actor run -> NoRootOrchestration ne run
ownedCoreNoExternal ne ExtendedLifecycleEnd = NoRootOrchestrationEnd
ownedCoreNoExternal ne (ExtendedLifecycleStep edge rest life owns later) =
  NoRootOrchestrationStep edge rest (lifecycleInternal ne edge life) (ownedCoreNoExternal ne later)
ownedCoreNoExternal {name} {key} {world} {error} {value} ne {actor}
    (ExtendedYieldedRegistrationStep {child} {component} {first = at} {middle} edge rest label later) =
  NoRootOrchestrationStep edge rest (notRoot label) (ownedCoreNoExternal ne later)
  where
    0 notRoot : (0 childLabel : transitionAction edge = OInsert child (ChildOf actor) component) ->
      RootOrchestrationStep ne edge -> Void
    notRoot childLabel (RootInsertStep rootLabel) = case trans (sym childLabel) rootLabel of Refl impossible
    notRoot childLabel (RootRetireStep _ _ _ rootLabel) = case trans (sym childLabel) rootLabel of Refl impossible
    notRoot childLabel (RootRemoveStep _ _ _ rootLabel) = case trans (sym childLabel) rootLabel of Refl impossible
ownedCoreNoExternal ne {actor} (ExtendedChildRetireStep edge rest child row found parent actual later) =
  NoRootOrchestrationStep edge rest (childControlInternal ne edge child actor row found parent (Left actual))
    (ownedCoreNoExternal ne later)
ownedCoreNoExternal ne {actor} (ExtendedChildRemoveStep edge rest child row found parent actual later) =
  NoRootOrchestrationStep edge rest (childControlInternal ne edge child actor row found parent (Right actual))
    (ownedCoreNoExternal ne later)
