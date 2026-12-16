module DGamma.L2R108ReachedCore

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R108NativeDecisions
import DGamma.L2R108OldRequestWord
import DGamma.L2R108RelocationStart

%default total
%unbound_implicits off

||| The actual reached six-edge move at the selected cut, before replaying
||| any suffix after the late Root. Equality is of ordered runtime snapshots.
public export
record ReachedCore {name, key, world, error : Type} {value : key -> Type}
    {0 a, oldLast, late : SystemState name key value world error} {0 core : Transitions a oldLast} {0 ordinal : Nat}
    (owner, child, root : name) (moving : Component key value world error)
    (lateEdge : Transition oldLast late) (cut : PhysicalCut core ordinal)
    (0 prior : DGamma.CP3.AvailabilityTrace name key world error value core) where
  constructor ReachedSixEdges
  start : RelocationStart (fst (nativeDecisions lateEdge)) (snd (nativeDecisions lateEdge)) owner child root moving cut prior
  selectedChild : Component key value world error
  reachedState : SystemState name key value world error
  reachedCore : Transitions (cutState cut) reachedState
  reachedTrail : DGamma.CP3.AvailabilityTrace name key world error value reachedCore
  0 reachedRequests : nativeRequests reachedCore = (OInsert root Root moving, OInsertTag) :: oldRequestWord owner child selectedChild
  0 endpointSnapshot : runtimeSnapshot reachedState = runtimeSnapshot late
