module DGamma.R269LocalReleaseGuard

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247ControlPhase
import DGamma.R269LocalHit

%default total
%unbound_implicits off

||| Native checked Remove, retired/inactive/childless phase and actual
||| shared declarations at the localized reached cut.
public export
record R269LocalReleaseGuard
  {name, key, world, error : Type} {value : key -> Type} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final, start, end, first, bound : SystemState name key value world error}
  {tape : Transitions initial final} {front : Transitions initial start} {segment : Transitions start end}
  {owner : name} {core : Transitions first bound} {component : Component key value world error}
  (release : AttachedRelease name key world error value nameEq owner core component)
  {hit : LocatedActionOccurrence (ORemove (releasedChild release)) tape}
  (local : R269LocalHit front segment hit) where
  constructor MkR269LocalReleaseGuard
  localRow : Fiber name key value world error
  0 localFound : lookupFiber @{nameEq} (releasedChild release) (registry (actionBeforeState (localHit local))) = Just localRow
  0 localChecked : checkedApplyAction @{nameEq} @{keyEq} (ORemove (releasedChild release)) (actionBeforeState (localHit local)) =
    Just (transitionTag (locatedTransition (localHit local)), actionAfterState (localHit local))
  0 localRemovePhase : R247ControlPhase nameEq {controlled = releasedChild release} LocalRemove
    (actionBeforeState (localHit local)) (actionAfterState (localHit local)) (transitionTag (locatedTransition (localHit local))) localRow
  0 localChildOf : fiberParent localRow = ChildOf owner
  0 localChildDeclares : Elem (sharedProvision release) (dependencies (componentProvisions (fiberComponent localRow)))
  0 localRootDeclares : Elem (sharedProvision release) (dependencies (componentProvisions component))
