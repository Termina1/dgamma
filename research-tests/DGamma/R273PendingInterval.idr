module DGamma.R273PendingInterval

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R268BeforeMeasured
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Literal [Begin, pending) split with a checked native opening. The
||| right exterior is exactly the dependent suffix *at* the pending site.
public export
record R273PendingInterval
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, final : SystemState name key value world error} {tape : Transitions initial final}
  (owner, root : name) (component : Component key value world error) (beginAt, pendingAt : Nat)
  (pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape) where
  constructor MkR273PendingInterval
  pre : SystemState name key value world error
  opened : SystemState name key value world error
  stop : SystemState name key value world error
  earlier : Transitions initial pre
  opening : BeginStep nameEq keyEq owner pre opened
  body : Transitions opened stop
  exterior : Transitions stop final
  0 earlierAt : transitionCount earlier = beginAt
  0 bodyEndAt : S beginAt + transitionCount body = pendingAt
  0 exteriorIsPending : the (state : SystemState name key value world error ** Transitions state final)
    (stop ** exterior) = (cutState (r268BeforeMeasured pending) ** cutBack (r268BeforeMeasured pending))
  0 intervalExact : appendTransitions earlier
    (MoreTransitions (beginTransition opening) (appendTransitions body exterior)) = tape
  0 bodyAligned : AlignedTransitions name key world error value nameEq keyEq body
