module DGamma.CP5L3R11CrossedOriginalRootControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOriginalRootGuards
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Relate the actual original root to a single control representative. This
||| does not say the real owned table is definitionally equal to emptyOwned.
public export
0 l3r11CrossedOriginalRootControl : (side : Bool) ->
  FiberControlMaybeRelated
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 0 (registry (DPair.fst (l3r7FixtureReach side))))
    (Just (MkFiber (l3r7FixtureComponent 0) Root True emptyOwned (Inactive Nothing)))
l3r11CrossedOriginalRootControl side = case l3r11CrossedOriginalRootGuards side of
  (shape, phase) => observe
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 0 (registry (DPair.fst (l3r7FixtureReach side)))) shape phase
  where
    0 build : (parent : Parent Nat) -> (retiredFlag : Bool) -> (component : Component Void (const Unit) Unit Void) ->
      (table : OwnedTable Void (const Unit) (componentProvisions component)) ->
      (phase : Lifecycle Void (const Unit) Unit Void Nat (dependencies (componentDependencies component))
        (componentProvisions component)) ->
      (parent, retiredFlag, component) = (Root, True, l3r7FixtureComponent 0) -> isInactive phase = True ->
      FiberControlMaybeRelated (Just (MkFiber component parent retiredFlag table phase))
        (Just (MkFiber (l3r7FixtureComponent 0) Root True emptyOwned (Inactive Nothing)))
    build _ _ _ table (Inactive Nothing) Refl _ = SomeControlFibers
      (FibersControlRelated Root Root True True table emptyOwned
        (Inactive Nothing) (Inactive Nothing) Refl Refl (InactiveControls Refl))
    build _ _ _ _ (Inactive (Just failure)) _ _ = absurd failure
    build _ _ _ _ (Reloading _ _ _) _ inactive = case inactive of Refl impossible
    build _ _ _ _ (Active _ _) _ inactive = case inactive of Refl impossible
    build _ _ _ _ (Unloading _ _ _) _ inactive = case inactive of Refl impossible

    0 observe : (row : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      map (\fiber => (fiberParent fiber, retired fiber, fiberComponent fiber)) row = Just (Root, True, l3r7FixtureComponent 0) ->
      map (\fiber => isInactive (fiberLifecycle fiber)) row = Just True ->
      FiberControlMaybeRelated row
        (Just (MkFiber (l3r7FixtureComponent 0) Root True emptyOwned (Inactive Nothing)))
    observe Nothing shape _ = case shape of Refl impossible
    observe (Just (MkFiber component parent retiredFlag table phase)) shape inactive =
      build parent retiredFlag component table phase (justInjective shape) (justInjective inactive)
