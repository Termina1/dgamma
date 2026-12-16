module DGamma.L2R109WholeRelocation

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72PhysicalCut
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix

%default total
%unbound_implicits off

||| Successful whole relocation. Runtime tape and availability are retained
||| together; the physical splice, observations and equality are erased.
public export
record WholeRelocation {name, key, world, error : Type} {value : key -> Type}
    {0 a, z : SystemState name key value world error} {0 original : Transitions a z} {0 k : Nat}
    (owner, child, root : name) (moving : Component key value world error)
    (birth : LocatedActionOccurrence (OInsert root Root moving) original)
    (cut : PhysicalCut (beforeActionOccurrence birth) k)
    (0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) where
  constructor ReachedWhole
  movedCore : ReachedCore owner child root moving (locatedTransition birth) cut prior
  continued : ReplayedSuffix (afterActionOccurrence birth) (reachedState movedCore)
  wholeTape : Transitions a (suffixDestination continued)
  wholeAvailability : DGamma.CP3.AvailabilityTrace name key world error value wholeTape
  0 wholeSplice : wholeTape = appendTransitions (cutPrefix cut) (appendTransitions (reachedCore movedCore) (suffixTape continued))
  0 wholeSameExternal : (observe : DecEq name) -> SameExternalOrchestration observe original wholeTape
  0 wholeSnapshot : runtimeSnapshot z = runtimeSnapshot (suffixDestination continued)
