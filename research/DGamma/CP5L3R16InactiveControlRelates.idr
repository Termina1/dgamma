module DGamma.CP5L3R16InactiveControlRelates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R16InactiveControlView
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Reify absent or clean inactive ordinary controls under identity, from
||| observations of both actual lookup values. Void excludes failed outcomes.
public export
0 l3r16InactiveControlRelates :
  (left, right : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
  l3r16InactiveControlView left = l3r16InactiveControlView right ->
  (case l3r16InactiveControlView left of
     Nothing => True
     Just (_, _, _, inactive) => inactive) = True ->
  MaybeFiberRelatedBy identityNameBijection left right
l3r16InactiveControlRelates Nothing Nothing _ _ = RenamedAbsent
l3r16InactiveControlRelates Nothing (Just _) Refl _ impossible
l3r16InactiveControlRelates (Just _) Nothing Refl _ impossible
l3r16InactiveControlRelates (Just (MkFiber a p r t phaseL)) (Just (MkFiber b q s u phaseR)) exact inactive =
  build a b p q r s t u phaseL phaseR
    (cong fst (justInjective exact)) (cong (fst . snd) (justInjective exact))
    (cong (fst . snd . snd) (justInjective exact)) inactive
    (cong (snd . snd . snd) (justInjective exact))
  where
    0 sameParent : (parent : Parent Nat) -> ParentRelatedBy identityNameBijection parent parent
    sameParent Root = RootsRelated
    sameParent (ChildOf actor) = ChildrenRelated Refl

    0 sameInactive : {deps : List Void} -> {provides : CoeffectSpec Void} ->
      (left, right : Lifecycle Void (const Unit) Unit Void Nat deps provides) ->
      isInactive left = True -> isInactive left = isInactive right ->
      LifecycleRelatedBy identityNameBijection left right
    sameInactive (Inactive Nothing) (Inactive Nothing) _ _ = RenamedInactive Refl
    sameInactive (Inactive Nothing) (Inactive (Just error)) _ _ = absurd error
    sameInactive (Inactive Nothing) (Reloading _ _ _) _ Refl impossible
    sameInactive (Inactive Nothing) (Active _ _) _ Refl impossible
    sameInactive (Inactive Nothing) (Unloading _ _ _) _ Refl impossible
    sameInactive (Inactive (Just error)) _ _ _ = absurd error
    sameInactive (Reloading _ _ _) _ Refl _ impossible
    sameInactive (Active _ _) _ Refl _ impossible
    sameInactive (Unloading _ _ _) _ Refl _ impossible

    0 build : (a, b : Component Void (const Unit) Unit Void) ->
      (p, q : Parent Nat) -> (r, s : Bool) ->
      (t : OwnedTable Void (const Unit) (componentProvisions a)) ->
      (u : OwnedTable Void (const Unit) (componentProvisions b)) ->
      (phaseL : Lifecycle Void (const Unit) Unit Void Nat (dependencies (componentDependencies a)) (componentProvisions a)) ->
      (phaseR : Lifecycle Void (const Unit) Unit Void Nat (dependencies (componentDependencies b)) (componentProvisions b)) ->
      a = b -> p = q -> r = s -> isInactive phaseL = True -> isInactive phaseL = isInactive phaseR ->
      MaybeFiberRelatedBy identityNameBijection (Just (MkFiber a p r t phaseL)) (Just (MkFiber b q s u phaseR))
    build a _ p _ r _ t u phaseL phaseR Refl Refl Refl isClean same =
      RenamedPresent (RenamedFibers p p r r t u phaseL phaseR (sameParent p) Refl
        (sameInactive phaseL phaseR isClean same))
