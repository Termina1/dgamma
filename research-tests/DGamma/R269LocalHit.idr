module DGamma.R269LocalHit

import Data.Nat
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Same physical occurrence made local to a typed segment. The cut is
||| pinned to the original global hit and can transport its exact lookup.
public export
record R269LocalHit
  {name, key, world, error : Type} {value : key -> Type}
  {initial, start, end, final : SystemState name key value world error} {tape : Transitions initial final}
  {request : Action name key value world error}
  (front : Transitions initial start) (segment : Transitions start end) (hit : LocatedActionOccurrence request tape) where
  constructor MkR269LocalHit
  localHit : LocatedActionOccurrence request segment
  0 localPosition : locatedActionOrdinal hit = transitionCount front + locatedActionOrdinal localHit
  0 localBefore : actionBeforeState hit = actionBeforeState localHit
