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
