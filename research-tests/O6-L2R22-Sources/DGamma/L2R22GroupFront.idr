module DGamma.L2R22GroupFront

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6FrontNormal
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R21Group
import DGamma.L2R22GroupMeasure
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The old front classifier and the native phase owner inspect the same
||| actual source. A matched child owner excludes root Retire AND Remove.
export
0 ownedControlsAreNotRoots : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (source : SystemState name key value world error) -> (child, owner : name) ->
  (0 owned : phaseActionOwner nameEq source (ORetire child) = Just owner) ->
  (DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORetire child) source = False,
   DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORemove child) source = False)
ownedControlsAreNotRoots {name} {key} {world} {error} {value} nameEq source child owner owned =
  fromLookup (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry source)) Refl owned
  where
    0 fromLookup : (found : Maybe (Fiber name key value world error)) ->
      (0 lookupExact : lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry source) = found) ->
      (0 observedOwner : phaseControlOwner nameEq child source found lookupExact = Just owner) ->
      (DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORetire child) source = False,
       DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORemove child) source = False)
    fromLookup Nothing lookupExact observedOwner = absurd observedOwner
    fromLookup (Just fiber) lookupExact observedOwner =
      fromParent (fiberParent fiber) Refl observedOwner
      where
        0 fromParent : (parent : Parent name) -> (0 stateParent : fiberParent fiber = parent) ->
          (0 selected : phaseParentOwner parent = Just owner) ->
          (DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORetire child) source = False,
           DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORemove child) source = False)
        fromParent Root stateParent selected = absurd selected
        fromParent (ChildOf host) stateParent _ = rewrite lookupExact in rewrite stateParent in (Refl, Refl)

||| Translate an ACTUAL owner observation to absence of a root at this edge.
export
0 ownerExcludesRootInput : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (source : SystemState name key value world error) ->
  (action : Action name key value world error) -> (owner : name) ->
  (0 actual : phaseActionOwner nameEq source action = Just owner) ->
  DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq action source = False
ownerExcludesRootInput nameEq source (OInsert actor Root comp) owner actual = absurd actual
ownerExcludesRootInput nameEq source (OInsert actor (ChildOf host) comp) owner actual = Refl
ownerExcludesRootInput nameEq source (ORetire child) owner actual = fst (ownedControlsAreNotRoots nameEq source child owner actual)
ownerExcludesRootInput nameEq source (ORemove child) owner actual = snd (ownedControlsAreNotRoots nameEq source child owner actual)
ownerExcludesRootInput nameEq source (LBegin actor) owner actual = Refl
ownerExcludesRootInput nameEq source (LAdvance actor) owner actual = Refl
ownerExcludesRootInput nameEq source (LDivert actor) owner actual = Refl
ownerExcludesRootInput nameEq source (LUnload actor) owner actual = Refl
ownerExcludesRootInput nameEq source (LLeave actor) owner actual = Refl

||| On a proven internal native edge both old acceptance checks see only the
||| tail; the actual lifecycle bit is still threaded into that tail.
export
0 frontSilentNativeStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, source, middle, last : SystemState name key value world error} ->
  {global : Transitions initial final} -> {rest : Transitions middle last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (ordinal : Nat) -> (seen : Bool) -> (edge : Transition source middle) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest) ->
  (0 internal : DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq
    (transitionAction edge) source = False) ->
  scanFrontDisposition nameEq keyEq whole ordinal seen
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source edge rest tail) =
  scanFrontDisposition nameEq keyEq whole (S ordinal) (seen || isLifecycleAction (transitionAction edge)) tail
frontSilentNativeStep {source} nameEq keyEq whole ordinal seen (Fired ne ke action tag checked) tail internal =
  rewrite internal in headSilent seen (rootControlAction action) (scanFrontDisposition nameEq keyEq whole (S ordinal) (seen || isLifecycleAction action) tail)
  where
    0 headSilent : (seenLife, isControl : Bool) -> (result : (Bool, Bool)) ->
      frontControlHead (not (seenLife && False && not (originForced nameEq keyEq whole (rootOriginAt nameEq (actionOwner action) ordinal (scanRootCatalog 0 whole)))))
        (not (isControl && False && originForced nameEq keyEq whole (rootOriginAt nameEq (actionOwner action) ordinal (scanRootCatalog 0 whole)))) result = result
    headSilent False False (a, b) = Refl
    headSilent False True (a, b) = Refl
    headSilent True False (a, b) = Refl
    headSilent True True (a, b) = Refl

||| Owned core heads do not constrain the later accepted region. We retain
||| their physical offset and actual lifecycle-seen bit, not an empty prefix.
export
0 frontAcrossOwnedPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, source, mid, last : SystemState name key value world error} ->
  {global : Transitions initial final} -> {pre : Transitions source mid} -> {post : Transitions mid last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (ordinal : Nat) -> (seen : Bool) ->
  (prior : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (suffix : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value post) ->
  (0 owned : All (\event => fst event = Just owner) (phaseEvents nameEq prior)) ->
  (0 tailOK : (flag : Bool) -> scanFrontDisposition nameEq keyEq whole (transitionCount pre + ordinal) flag suffix = (True, True)) ->
  scanFrontDisposition nameEq keyEq whole ordinal seen (appendAvailability prior suffix) = (True, True)
frontAcrossOwnedPrefix nameEq keyEq owner whole ordinal seen (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) suffix [] tailOK = tailOK seen
frontAcrossOwnedPrefix {post} nameEq keyEq owner whole ordinal seen
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest tail) suffix (found :: restOwned) tailOK =
  trans (frontSilentNativeStep nameEq keyEq whole ordinal seen (Fired ne ke action tag checked)
    (appendAvailability tail suffix) (ownerExcludesRootInput nameEq source action owner found))
    (frontAcrossOwnedPrefix nameEq keyEq owner whole (S ordinal) (seen || isLifecycleAction action) tail suffix restOwned
      (\flag => replace {p = \at => scanFrontDisposition nameEq keyEq whole at flag suffix = (True, True)}
        (plusSuccRightSucc (transitionCount rest) ordinal) (tailOK flag)))
