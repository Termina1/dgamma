module DGamma.CP5CanonicalRootLifetimeCapital

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5CanonicalRootLifetime
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
0 rootLifetimeCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {baseL, baseR : SystemState name key value world error} ->
  (old : RootLifetime name key world error value ne ke actor component baseL) ->
  (new : RootLifetime name key world error value ne ke actor component baseR) ->
  OccurrenceCapitalAt (rootLifetimeTape old) (rootLifetimeTape new)
rootLifetimeCapital {name} {key} {world} {error} {value} {ne} {ke} {actor} {component} {baseL} {baseR}
  old@(MkRootLifetime bornL retiredL bL rL uL birthL retireL removeL)
  (MkRootLifetime bornR retiredR bR rR uR birthR retireR removeR) selected occurs = atBirth selected occurs
  where
    0 atRemove : {p, q : SystemState name key value world error} -> (edge : Transition p q) ->
      OccursIn edge (MoreTransitions (Fired {before = retiredR} {afterState = baseR} ne ke (ORemove actor) uR removeR) NoTransitions) ->
      OccurrenceCapital (rootLifetimeTape old) edge
    atRemove _ OccursHere = MkOccurrenceCapital retiredL baseL (Fired ne ke (ORemove actor) uL removeL) (OccursLater (OccursLater OccursHere))
      (recheckedControlReplay ne ke (ORemove actor) uL uR removeL removeR Refl)
    atRemove _ (OccursLater none) = void (noOccurrenceInEmpty none)

    0 atRetire : {p, q : SystemState name key value world error} -> (edge : Transition p q) ->
      OccursIn edge (MoreTransitions (Fired {before = bornR} {afterState = retiredR} ne ke (ORetire actor) rR retireR)
        (MoreTransitions (Fired {before = retiredR} {afterState = baseR} ne ke (ORemove actor) uR removeR) NoTransitions)) ->
      OccurrenceCapital (rootLifetimeTape old) edge
    atRetire _ OccursHere = MkOccurrenceCapital bornL retiredL (Fired ne ke (ORetire actor) rL retireL) (OccursLater OccursHere)
      (recheckedControlReplay ne ke (ORetire actor) rL rR retireL retireR Refl)
    atRetire edge (OccursLater next) = atRemove edge next

    0 atBirth : {p, q : SystemState name key value world error} -> (edge : Transition p q) ->
      OccursIn edge (rootLifetimeTape {ne} {ke} {actor} {component} {base = baseR} (MkRootLifetime bornR retiredR bR rR uR birthR retireR removeR)) ->
      OccurrenceCapital (rootLifetimeTape old) edge
    atBirth _ OccursHere = MkOccurrenceCapital baseL bornL (Fired ne ke (OInsert actor Root component) bL birthL) OccursHere
      (recheckedControlReplay ne ke (OInsert actor Root component) bL bR birthL birthR Refl)
    atBirth edge (OccursLater next) = atRetire edge next

||| The moved loop rechecks real guards. Its actual command generators
||| reindex to the old loop; every other cut/edge comes from the untouched
||| travel span. No sequence of literal adjacent diamonds is required.
export
0 placedRootLifetimeCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {from, to : SystemState name key value world error} -> {travel : Transitions from to} ->
  (old : RootLifetime name key world error value ne ke actor component to) ->
  (placed : RootLifetimePlacement ne ke actor component travel) ->
  OccurrenceCapitalAt (appendTransitions travel (rootLifetimeTape old)) (realizeRootLifetimePlacement placed)
placedRootLifetimeCapital old (RootLifetimeHere rest accepted) target found =
  occurrenceCapitalAppend (rootLifetimeTape accepted) rest
    (\edge, occurs => widenOccurrenceCapital (\_, inOld => occurrenceAppendRight rest (rootLifetimeTape old) inOld)
      (rootLifetimeCapital old accepted edge occurs))
    (\edge, occurs => identicalOccurrenceCapital edge (occurrenceAppendLeft rest (rootLifetimeTape old) occurs)) target found
placedRootLifetimeCapital old (RootLifetimeLater step rest refused later) _ OccursHere =
  identicalOccurrenceCapital step OccursHere
placedRootLifetimeCapital old (RootLifetimeLater step rest refused later) edge (OccursLater appears) =
  widenOccurrenceCapital (\_, earlier => OccursLater earlier) (placedRootLifetimeCapital old later edge appears)

||| Definition 60 holds on the actual retimed native tape, including all
||| yielded inverse maps at arbitrary origins, not only physical effects at
||| the checked cuts.
export
0 placedRootLifetimeIndependent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {from, to : SystemState name key value world error} -> {travel : Transitions from to} ->
  (old : RootLifetime name key world error value ne ke actor component to) ->
  (placed : RootLifetimePlacement ne ke actor component travel) ->
  TraceIndependent name key world error value ke (appendTransitions travel (rootLifetimeTape old)) ->
  TraceIndependent name key world error value ke (realizeRootLifetimePlacement placed)
placedRootLifetimeIndependent {ke} old placed = independenceFromOccurrenceCapital ke (placedRootLifetimeCapital old placed)

private
0 prependQuietParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent, child : name} -> {before, cut, end : SystemState name key value world error} ->
  (step : Transition before cut) -> (tail : Transitions cut end) -> Not (ParentRecoveryStep parent step) ->
  ChildRetirementProvenance parent child tail -> ChildRetirementProvenance parent child (MoreTransitions step tail)
prependQuietParent step tail reject (ParentDoesNotRecover safe) = ParentDoesNotRecover (NoParentRecoveryStep step tail reject safe)
prependQuietParent step tail reject (ChildRetiredBeforeParent retires) = ChildRetiredBeforeParent (ChildRetiresLater step tail reject retires)

private
0 restrictRetirement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent, child : name} -> {before, cut, end : SystemState name key value world error} ->
  (prior : Transitions before cut) -> (later : Transitions cut end) ->
  ChildRetirementProvenance parent child (appendTransitions prior later) -> ChildRetirementProvenance parent child prior
restrictRetirement NoTransitions _ _ = ParentDoesNotRecover NoParentRecoveryEnd
restrictRetirement (MoreTransitions step rest) later (ParentDoesNotRecover (NoParentRecoveryStep _ _ reject safe)) =
  prependQuietParent step rest reject (restrictRetirement rest later (ParentDoesNotRecover safe))
restrictRetirement (MoreTransitions step rest) later (ChildRetiredBeforeParent (ChildRetiresNow _ _ exact)) =
  ChildRetiredBeforeParent (ChildRetiresNow step rest exact)
restrictRetirement (MoreTransitions step rest) later (ChildRetiredBeforeParent (ChildRetiresLater _ _ reject safe)) =
  prependQuietParent step rest reject (restrictRetirement rest later (ChildRetiredBeforeParent safe))

private
0 opCannotRecover : {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent : name} -> {from, to : SystemState name key value world error} -> (step : Transition from to) ->
  isLifecycleAction (transitionAction step) = False -> Not (ParentRecoveryStep parent step)
opCannotRecover step orchestration (ParentLeaves exact) = absurd (trans (sym orchestration) (cong isLifecycleAction exact))
opCannotRecover step orchestration (ParentDivertsBefore exact) = absurd (trans (sym orchestration) (cong isLifecycleAction exact))
opCannotRecover step orchestration (ParentDivertsAfter exact _) = absurd (trans (sym orchestration) (cong isLifecycleAction exact))
opCannotRecover step orchestration (ParentRaises exact _) = absurd (trans (sym orchestration) (cong isLifecycleAction exact))

private
0 prependLifetimeRetirement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {parent, child, actor : name} -> {component : Component key value world error} ->
  {cut, end : SystemState name key value world error} -> (loop : RootLifetime name key world error value ne ke actor component cut) ->
  (tail : Transitions cut end) -> ChildRetirementProvenance parent child tail ->
  ChildRetirementProvenance parent child (appendTransitions (rootLifetimeTape loop) tail)
prependLifetimeRetirement {ne} {ke} {actor} {component} (MkRootLifetime born retired b r u birth retire remove) tail prov =
  prependQuietParent (Fired ne ke (OInsert actor Root component) b birth) _ (opCannotRecover _ Refl)
    (prependQuietParent (Fired ne ke (ORetire actor) r retire) _ (opCannotRecover _ Refl)
      (prependQuietParent (Fired ne ke (ORemove actor) u remove) tail (opCannotRecover _ Refl) prov))

private
0 placedRetirement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {parent, child, actor : name} -> {component : Component key value world error} ->
  {from, to : SystemState name key value world error} -> {travel : Transitions from to} ->
  (old : RootLifetime name key world error value ne ke actor component to) ->
  (placed : RootLifetimePlacement ne ke actor component travel) ->
  ChildRetirementProvenance parent child (appendTransitions travel (rootLifetimeTape old)) ->
  ChildRetirementProvenance parent child (realizeRootLifetimePlacement placed)
placedRetirement old (RootLifetimeHere rest accepted) prov =
  prependLifetimeRetirement accepted rest (restrictRetirement rest (rootLifetimeTape old) prov)
placedRetirement old (RootLifetimeLater step rest refused later) (ParentDoesNotRecover (NoParentRecoveryStep _ _ reject safe)) =
  prependQuietParent step (realizeRootLifetimePlacement later) reject (placedRetirement old later (ParentDoesNotRecover safe))
placedRetirement old (RootLifetimeLater step rest refused later) (ChildRetiredBeforeParent (ChildRetiresNow _ _ exact)) =
  ChildRetiredBeforeParent (ChildRetiresNow step (realizeRootLifetimePlacement later) exact)
placedRetirement old (RootLifetimeLater step rest refused later) (ChildRetiredBeforeParent (ChildRetiresLater _ _ reject safe)) =
  prependQuietParent step (realizeRootLifetimePlacement later) reject (placedRetirement old later (ChildRetiredBeforeParent safe))

private
0 carryStepDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} ->
  {before, cut, endL, endR : SystemState name key value world error} ->
  {laterL : Transitions cut endL} -> {laterR : Transitions cut endR} ->
  (action : Action name key value world error) ->
  ({parent, child : name} -> ChildRetirementProvenance parent child laterL -> ChildRetirementProvenance parent child laterR) ->
  RegistrationStepDiscipline protocol ne action before laterL -> RegistrationStepDiscipline protocol ne action before laterR
carryStepDiscipline (OInsert _ Root _) _ rank = rank
carryStepDiscipline (OInsert _ (ChildOf _) _) transport (license, retires) = (license, transport retires)
carryStepDiscipline (ORetire _) _ _ = ()
carryStepDiscipline (ORemove _) _ _ = ()
carryStepDiscipline (LBegin _) _ _ = ()
carryStepDiscipline (LAdvance _) _ _ = ()
carryStepDiscipline (LDivert _) _ _ = ()
carryStepDiscipline (LLeave _) _ _ = ()
carryStepDiscipline (LUnload _) _ _ = ()

private
0 disciplineBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} ->
  {start, cut, end : SystemState name key value world error} -> (prior : Transitions start cut) -> (later : Transitions cut end) ->
  RegistrationDiscipline protocol ne (appendTransitions prior later) -> RegistrationDiscipline protocol ne prior
disciplineBefore NoTransitions _ _ = RegistrationDisciplineEnd
disciplineBefore {protocol} {ne} (MoreTransitions {first} step rest) later (RegistrationDisciplineStep _ _ current future) =
  RegistrationDisciplineStep step rest
    (carryStepDiscipline {protocol} {ne} {before = first} (transitionAction step) (restrictRetirement rest later) current)
    (disciplineBefore rest later future)

private
0 disciplineAfter : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} ->
  {start, cut, end : SystemState name key value world error} -> (prior : Transitions start cut) -> (later : Transitions cut end) ->
  RegistrationDiscipline protocol ne (appendTransitions prior later) -> RegistrationDiscipline protocol ne later
disciplineAfter NoTransitions _ actual = actual
disciplineAfter (MoreTransitions _ rest) later (RegistrationDisciplineStep _ _ _ future) = disciplineAfter rest later future

private
0 originalRootRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {actor : name} -> {component : Component key value world error} -> {cut : SystemState name key value world error} ->
  (loop : RootLifetime name key world error value ne ke actor component cut) -> RegistrationDiscipline protocol ne (rootLifetimeTape loop) ->
  (rank : Nat ** registrationRank protocol component = Just rank)
originalRootRank (MkRootLifetime _ _ _ _ _ _ _ _) (RegistrationDisciplineStep _ _ rank _) = rank

private
0 prependLifetimeDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {actor : name} -> {component : Component key value world error} -> {cut, end : SystemState name key value world error} ->
  (loop : RootLifetime name key world error value ne ke actor component cut) -> (tail : Transitions cut end) ->
  (rank : Nat ** registrationRank protocol component = Just rank) -> RegistrationDiscipline protocol ne tail ->
  RegistrationDiscipline protocol ne (appendTransitions (rootLifetimeTape loop) tail)
prependLifetimeDiscipline {ne} {ke} {actor} {component} (MkRootLifetime _ _ b r u birth retire remove) tail rank discipline =
  RegistrationDisciplineStep (Fired ne ke (OInsert actor Root component) b birth) _ rank
    (RegistrationDisciplineStep (Fired ne ke (ORetire actor) r retire) _ ()
      (RegistrationDisciplineStep (Fired ne ke (ORemove actor) u remove) tail () discipline))

||| Retiming does not license a new registration. The moved root uses its
||| original rank; every child yield stays at its same native cut and its
||| inverse provenance is transported through the non-recovering root loop.
export
0 placedRootLifetimeDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {actor : name} -> {component : Component key value world error} ->
  {from, to : SystemState name key value world error} -> {travel : Transitions from to} ->
  (old : RootLifetime name key world error value ne ke actor component to) ->
  (placed : RootLifetimePlacement ne ke actor component travel) ->
  RegistrationDiscipline protocol ne (appendTransitions travel (rootLifetimeTape old)) ->
  RegistrationDiscipline protocol ne (realizeRootLifetimePlacement placed)
placedRootLifetimeDiscipline old (RootLifetimeHere rest accepted) disc =
  prependLifetimeDiscipline accepted rest (originalRootRank old (disciplineAfter rest (rootLifetimeTape old) disc))
    (disciplineBefore rest (rootLifetimeTape old) disc)
placedRootLifetimeDiscipline {protocol} {ne} {from} old (RootLifetimeLater step rest refused later)
  (RegistrationDisciplineStep _ _ current tail) = RegistrationDisciplineStep step (realizeRootLifetimePlacement later)
    (carryStepDiscipline {protocol} {ne} {before = from} (transitionAction step) (placedRetirement old later) current)
    (placedRootLifetimeDiscipline old later tail)
