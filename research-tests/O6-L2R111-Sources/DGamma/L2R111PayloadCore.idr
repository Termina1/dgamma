module DGamma.L2R111PayloadCore

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R108EmptyPayload
import DGamma.L2R108ReachedCore

%default total
%unbound_implicits off

||| One actual six-edge tape and its selected insertion provenance. The
||| same component labels the original head and the reached request word;
||| emptiness is indexed by that component, not by an endpoint snapshot.
public export
record PayloadCore {name, key, world, error : Type} {value : key -> Type}
    {0 a, oldLast, late : SystemState name key value world error} {0 core : Transitions a oldLast} {0 ordinal : Nat}
    (owner, child, root : name) (moving : Component key value world error)
    (lateEdge : Transition oldLast late) (cut : PhysicalCut core ordinal)
    (0 prior : DGamma.CP3.AvailabilityTrace name key world error value core) where
  constructor ReachedPayloadCore
  nativeCore : ReachedCore owner child root moving lateEdge cut prior
  0 originalSelectedHead : (site : LocatedActionOccurrence (OInsert child (ChildOf owner) (selectedChild nativeCore)) (cutSuffix cut) **
    locatedActionOrdinal site = 0)
  0 selectedEmpty : EmptyPayload (selectedChild nativeCore)
