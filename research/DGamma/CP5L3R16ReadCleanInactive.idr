module DGamma.CP5L3R16ReadCleanInactive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R16InactiveControlView
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Reify a clean inactive control observation without replacing the
||| actual owned table. It returns an exact equality on the observed row.
public export
0 l3r16ReadCleanInactive :
  (row : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
  (component : Component Void (const Unit) Unit Void) -> (parent : Parent Nat) -> (marked : Bool) ->
  l3r16InactiveControlView row = Just (component, parent, marked, True) ->
  (table : OwnedTable Void (const Unit) (componentProvisions component) **
    row = Just (MkFiber component parent marked table (Inactive Nothing)))
l3r16ReadCleanInactive Nothing _ _ _ exact = case exact of Refl impossible
l3r16ReadCleanInactive (Just (MkFiber actual p r table phase)) component parent marked exact =
  observe actual p r table phase
    (cong fst (justInjective exact)) (cong (fst . snd) (justInjective exact))
    (cong (fst . snd . snd) (justInjective exact)) (cong (snd . snd . snd) (justInjective exact))
  where
    0 observe :
      (actual : Component Void (const Unit) Unit Void) -> (p : Parent Nat) -> (r : Bool) ->
      (table : OwnedTable Void (const Unit) (componentProvisions actual)) ->
      (phase : Lifecycle Void (const Unit) Unit Void Nat (dependencies (componentDependencies actual)) (componentProvisions actual)) ->
      actual = component -> p = parent -> r = marked -> isInactive phase = True ->
      (owned : OwnedTable Void (const Unit) (componentProvisions component) **
        Just (MkFiber actual p r table phase) = Just (MkFiber component parent marked owned (Inactive Nothing)))
    observe _ _ _ table (Inactive Nothing) Refl Refl Refl _ = (table ** Refl)
    observe _ _ _ _ (Inactive (Just failure)) _ _ _ _ = absurd failure
    observe _ _ _ _ (Reloading _ _ _) _ _ _ inactive = case inactive of Refl impossible
    observe _ _ _ _ (Active _ _) _ _ _ inactive = case inactive of Refl impossible
    observe _ _ _ _ (Unloading _ _ _) _ _ _ inactive = case inactive of Refl impossible
