module DGamma.L2R30LeafFrames

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionPlanSuccess
import DGamma.CP4ProgressNoDeadlock
import DGamma.L2R29ChildRemovals
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A source-only release credential. The precise binding (hence its full
||| declaration and lifecycle) is retained, independently of any next trace.
public export
record ReadyLeaf (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (owner, child : name) (source : Registry name key value world error) where
  constructor MkReadyLeaf
  leafFiber : Fiber name key value world error
  0 leafFound : lookupFiber {name} {key} {world} {error} {value} @{ne} child source = Just leafFiber
  0 leafParent : fiberParent leafFiber = ChildOf owner
  0 leafRetired : retired leafFiber = True
  0 leafInactive : isInactive (fiberLifecycle leafFiber) = True
  0 leafChildless : hasChild {name} {key} {world} {error} {value} @{ne} child source = False
