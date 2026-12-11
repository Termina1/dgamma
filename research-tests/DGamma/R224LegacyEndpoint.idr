module DGamma.R224LegacyEndpoint

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Core
import DGamma.Coeffects
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact view equality implies identity-renamed provider-word equality.
export
0 legacyIdentityView : {name, key : Type} -> {deps : List key} ->
  (left, right : View name deps) -> left = right -> ViewRelatedBy identityNameBijection left right
legacyIdentityView {name} left right exact = trans (idWord (viewProviders left)) (cong viewProviders exact)
  where
    0 idWord : (xs : List name) -> map id xs = xs
    idWord [] = Refl
    idWord (x :: xs) = cong (x ::) (idWord xs)

||| Transport every old control constructor. No equality of the whole
||| registry is used, and the accumulator relation stays pointwise.
export
0 legacyIdentityLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  {left, right : Lifecycle key value world error name deps provision} ->
  LifecycleControlRelated left right -> LifecycleRelatedBy identityNameBijection left right
legacyIdentityLifecycle (InactiveControls outcome) = RenamedInactive outcome
legacyIdentityLifecycle (ReloadingControls {leftView} {rightView} remaining acc view) =
  RenamedReloading remaining acc (legacyIdentityView leftView rightView view)
legacyIdentityLifecycle {error} (ActiveControls {leftView} {rightView} acc view) =
  RenamedActive {error} acc (legacyIdentityView leftView rightView view)
legacyIdentityLifecycle (UnloadingControls {leftView} {rightView} acc view outcome) =
  RenamedUnloading acc (legacyIdentityView leftView rightView view) outcome

export
0 legacyIdentityParent : {name : Type} ->
  (left, right : Parent name) -> left = right -> ParentRelatedBy identityNameBijection left right
legacyIdentityParent Root Root _ = RootsRelated
legacyIdentityParent Root (ChildOf _) Refl impossible
legacyIdentityParent (ChildOf _) Root Refl impossible
legacyIdentityParent {name} (ChildOf x) (ChildOf y) exact = ChildrenRelated (cong (childOr x) exact)
  where
    childOr : name -> Parent name -> name
    childOr fallback Root = fallback
    childOr fallback (ChildOf child) = child

export
0 legacyIdentityControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {left, right : Maybe (Fiber name key value world error)} ->
  FiberControlMaybeRelated left right -> MaybeFiberRelatedBy identityNameBijection left right
legacyIdentityControl NoControlFibers = RenamedAbsent
legacyIdentityControl
  (SomeControlFibers (FibersControlRelated lp rp lr rr lt rt ll rl parent retired lifecycle)) =
    RenamedPresent (RenamedFibers lp rp lr rr lt rt ll rl (legacyIdentityParent lp rp parent) retired
      (legacyIdentityLifecycle lifecycle))
