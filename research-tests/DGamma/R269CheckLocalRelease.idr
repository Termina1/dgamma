module DGamma.R269CheckLocalRelease

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import DGamma.R247ControlPhase
import DGamma.R247LocatedCheckedEquation
import DGamma.R247ReadControlPhase
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import DGamma.R269LocalHit
import DGamma.R269LocalReleaseGuard

%default total
%unbound_implicits off

||| Use the reached row at the equal pre-state, then invert the actual
||| local checked Remove. Do not copy the source phase or successor.
public export
0 r269CheckLocalRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} -> {coreAt : Nat} ->
  {observed : R266ReleaseOccurrence release chain coreAt} -> R266ReturnedRelease observed ->
  {front : Transitions initial start} -> {segment : Transitions start end} ->
  (local : R269LocalHit front segment (returnedRemove observed)) ->
  AlignedTransitions name key world error value nameEq keyEq segment -> R269LocalReleaseGuard {keyEq} release local
r269CheckLocalRelease {nameEq} {keyEq} {release} {observed} returned local aligned =
  check (replace {p = \state => lookupFiber @{nameEq} (releasedChild release) (registry state) =
    Just (controlNewRow (releaseRows returned))} (localBefore local) (controlNewFound (releaseRows returned)))
  where
    0 check : lookupFiber @{nameEq} (releasedChild release) (registry (actionBeforeState (localHit local))) =
      Just (controlNewRow (releaseRows returned)) -> R269LocalReleaseGuard {keyEq} release local
    check found = MkR269LocalReleaseGuard (controlNewRow (releaseRows returned)) found
      (r247LocatedCheckedEquation nameEq keyEq aligned (localHit local))
      (r247ReadControlPhase nameEq keyEq aligned (releasedChild release) LocalRemove (localHit local)
        (controlNewRow (releaseRows returned)) found)
      (reachedChildParent returned) (reachedChildDeclares returned) (originalRootDeclares returned)
