module DGamma.R244TerminalResolutionObstruction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| A failed early resolver for the real following Begin's component
||| precludes the earlier checked guard across a foreign terminal edge.
||| This is a local obstruction, not an inhabitant of a failing history.
public export
0 r244TerminalResolutionObstruction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, cut, opened : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, cut)) ->
  Not (actor = actionOwner action) ->
  (opening : O20BeginObservation name key world error value nameEq keyEq actor cut opened) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies (beginObservedComponent opening))) (registry before) = Nothing) ->
  Not (CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag)
r244TerminalResolutionObstruction {name} {key} {world} {error} {value} nameEq keyEq actor before cut opened
    action tag checked distinct opening missing early =
  reject (o20ObserveActualBegin nameEq keyEq actor before (earlyApplicationFinal early)
    (MkBeginStep (earlyApplicationChecked early)))
  where
    0 reject : O20BeginObservation name key world error value nameEq keyEq actor before (earlyApplicationFinal early) -> Void
    reject seen = contradict (replace
      {p = \component => (v : View name (dependencies (componentDependencies component)) **
        resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
          (dependencies (componentDependencies component)) (registry before) = Just v)}
      exactComponent (beginObservedView seen ** beginObservedResolved seen))
      where
        0 contradict : (v : View name (dependencies (componentDependencies (beginObservedComponent opening))) **
          resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
            (dependencies (componentDependencies (beginObservedComponent opening))) (registry before) = Just v) -> Void
        contradict (_ ** resolves) = uninhabited (trans (sym missing) resolves)

        0 exactComponent : beginObservedComponent seen = beginObservedComponent opening
        exactComponent = cong fiberComponent (justInjective (trans (sym (beginObservedFound seen))
          (trans (sym (systemLocalUpdateForeign nameEq actor (actionOwner action) distinct before cut
            (applyActionLocalUpdate nameEq keyEq action before cut tag
              (checkedActionProjects nameEq keyEq action before cut tag checked)))) (beginObservedFound opening))))
