module DGamma.CP5L3R45ClosedLifeAtLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4ProgressReliance
import DGamma.CP4SupportQuiescence
import DGamma.CP5L3R45ClosedLife
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a literal row at its own quiet, nonfailed endpoint. Quiet alone
||| excludes the two transient phases, but not a failed inactive row. The
||| active case reads and checks the actual target rather than trusting a
||| cross-endpoint view relation.
public export
0 l3r45ClosedLifeAtLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) ->
  quiet @{nameEq} @{keyEq} state = True -> noFailedFibers state = True ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell ->
  L3R45ClosedLife (fiberLifecycle cell) (targetFiber @{nameEq} @{keyEq} cell (registry state))
l3r45ClosedLifeAtLookup nameEq keyEq state quietEnd noFailure actor cell@(MkFiber component parent bit table (Inactive Nothing)) found =
  seeTarget (targetFiber @{nameEq} @{keyEq} cell (registry state)) Refl
    (quietFiberFromState nameEq keyEq state quietEnd actor cell found)
  where
    0 seeTarget : (seen : Maybe (View name (dependencies (componentDependencies component)))) ->
      targetFiber @{nameEq} @{keyEq} cell (registry state) = seen -> isNothing seen = True ->
      L3R45ClosedLife (fiberLifecycle cell) (targetFiber @{nameEq} @{keyEq} cell (registry state))
    seeTarget Nothing exact _ = replace {p = \target => L3R45ClosedLife (fiberLifecycle cell) target} (sym exact) QuietClean
    seeTarget (Just _) _ valid = void (uninhabited valid)
l3r45ClosedLifeAtLookup nameEq keyEq state quietEnd noFailure actor cell@(MkFiber _ _ _ _ (Inactive (Just outcome))) found =
  void (uninhabited (noFailureFromState nameEq state noFailure actor cell found))
l3r45ClosedLifeAtLookup nameEq keyEq state quietEnd noFailure actor cell@(MkFiber _ _ _ _ (Reloading rest undo view)) found =
  void (uninhabited (quietFiberFromState nameEq keyEq state quietEnd actor cell found))
l3r45ClosedLifeAtLookup nameEq keyEq state quietEnd noFailure actor cell@(MkFiber _ _ _ _ (Unloading undo view outcome)) found =
  void (uninhabited (quietFiberFromState nameEq keyEq state quietEnd actor cell found))
l3r45ClosedLifeAtLookup nameEq keyEq state quietEnd noFailure actor cell@(MkFiber component parent bit table (Active undo view)) found =
  seeTarget (targetFiber @{nameEq} @{keyEq} cell (registry state)) Refl
    (quietFiberFromState nameEq keyEq state quietEnd actor cell found)
  where
    0 seeTarget : (seen : Maybe (View name (dependencies (componentDependencies component)))) ->
      targetFiber @{nameEq} @{keyEq} cell (registry state) = seen -> targetMatches @{nameEq} seen view = True ->
      L3R45ClosedLife (fiberLifecycle cell) (targetFiber @{nameEq} @{keyEq} cell (registry state))
    seeTarget Nothing _ valid = void (uninhabited valid)
    seeTarget (Just target) exact valid = replace {p = \at => L3R45ClosedLife (fiberLifecycle cell) at}
      (sym (trans exact (cong Just (viewEqTrueEqual nameEq target view valid)))) (QuietActive undo view)
