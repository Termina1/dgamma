module DGamma.L2R27FreshControlPair

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionChildlessInvariant
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4RuntimeBindings
import DGamma.L2R21Episode
import DGamma.L2R23CandidateWord
import DGamma.L2R3Attached
import DGamma.L2R26BundleControls
import DGamma.L2R26StableActivity
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native pair and endpoints, indexed by its actual source. Each edge
||| carries the checked evaluator equation, not just its predicted label.
public export
record FreshRootControlPair (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (root : name) (component : Component key value world error)
  (source : SystemState name key value world error) where
  constructor MkFreshRootControlPair
  retiredCut : SystemState name key value world error
  removedCut : SystemState name key value world error
  0 retireNativeCheck : checkedApplyAction @{ne} @{ke} (ORetire root) source = Just (ORetireTag, retiredCut)
  0 removeNativeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) retiredCut = Just (ORemoveTag, removedCut)
  0 retiredCutBinding : lookupFiber {name} {key} {value} {world} {error} @{ne} root (registry retiredCut) = Just (retireFiber (freshFiber component Root))
  0 removedCutBinding : lookupFiber {name} {key} {value} {world} {error} @{ne} root (registry removedCut) = Nothing
