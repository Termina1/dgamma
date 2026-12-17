module DGamma.R248IdentityRenamedControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O20EndpointRebaseBoundarySpike

%default total
%unbound_implicits off

||| Lift an owned relational replay control to the identity name map.
||| Preserve the existing component, lifecycle, undo, views and outcomes;
||| this is a conversion between proof relations, not between states.
public export
0 r248IdentityRenamedControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {left, right : Maybe (Fiber name key value world error)} ->
  FiberControlMaybeRelated left right -> MaybeFiberRelatedBy identityNameBijection left right
r248IdentityRenamedControls NoControlFibers = RenamedAbsent
r248IdentityRenamedControls {name} {key} {world} {error} {value}
    (SomeControlFibers (FibersControlRelated leftParent rightParent leftRetired rightRetired leftTable rightTable leftLife rightLife parents retiredSame life)) =
  RenamedPresent (RenamedFibers leftParent rightParent leftRetired rightRetired leftTable rightTable leftLife rightLife
    (replace {p = ParentRelatedBy identityNameBijection leftParent} parents (o20IdentityParent leftParent)) retiredSame
    (upgrade leftLife rightLife life))
  where
    0 upgrade : {deps : List key} -> {provision : CoeffectSpec key} ->
      (leftLife, rightLife : Lifecycle key value world error name deps provision) ->
      LifecycleControlRelated leftLife rightLife -> LifecycleRelatedBy identityNameBijection leftLife rightLife
    upgrade _ _ (InactiveControls outcome) = RenamedInactive outcome
    upgrade (Reloading _ _ leftView) _ (ReloadingControls remaining accum views) =
      RenamedReloading remaining accum (trans (o20IdentityProviderWord (viewProviders leftView)) (cong viewProviders views))
    upgrade (Active _ leftView) _ (ActiveControls accum views) =
      RenamedActive {error} accum (trans (o20IdentityProviderWord (viewProviders leftView)) (cong viewProviders views))
    upgrade (Unloading _ leftView _) _ (UnloadingControls accum views outcome) =
      RenamedUnloading accum (trans (o20IdentityProviderWord (viewProviders leftView)) (cong viewProviders views)) outcome
