module DGamma.R234OriginalDisposal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Erased-use view of the first two source transitions. Only name equality,
||| root parent shape and stored history are inspected by recognition.
public export
record OriginalDisposal
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (owner : name) (history : List name)
  {before, final : SystemState name key value world error}
  (suffix : Transitions before final) where
  constructor MkOriginalDisposal
  disposalRoot : name
  disposalResident : Fiber name key value world error
  disposalMiddle : SystemState name key value world error
  disposalEnd : SystemState name key value world error
  disposalRest : Transitions disposalEnd final
  0 disposalForeign : Not (owner = disposalRoot)
  0 disposalBundled : Elem disposalRoot history
  0 disposalFound : lookupFiber @{nameEq} disposalRoot (registry before) = Just disposalResident
  0 disposalRooted : fiberParent disposalResident = Root
  0 disposalRetire : checkedApplyAction @{nameEq} @{keyEq} (ORetire disposalRoot) before = Just (ORetireTag, disposalMiddle)
  0 disposalRemove : checkedApplyAction @{nameEq} @{keyEq} (ORemove disposalRoot) disposalMiddle = Just (ORemoveTag, disposalEnd)
  0 disposalSplit : MoreTransitions (Fired nameEq keyEq (ORetire disposalRoot) ORetireTag disposalRetire)
    (MoreTransitions (Fired nameEq keyEq (ORemove disposalRoot) ORemoveTag disposalRemove) disposalRest) = suffix
