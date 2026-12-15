module DGamma.L2R70LiveEndpointRow

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| Native endpoint lookup and the static/live fields that CP3's support
||| algorithm reads. This is not equality between registries or fibers.
public export
record LiveEndpointRow (state : SystemState Nat Bool (\_ => Unit) Unit String)
  (actor : Nat) (parent : Parent Nat) (comp : Component Bool (\_ => Unit) Unit String) where
  constructor MkLiveEndpointRow
  actualRow : Fiber Nat Bool (\_ => Unit) Unit String
  0 actualFound : lookupFiber @{fst fixtureDictionaries} actor (registry state) = Just actualRow
  0 actualParent : fiberParent actualRow = parent
  0 actualComponent : fiberComponent actualRow = comp
  0 actualLive : retired actualRow = False
