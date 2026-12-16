module DGamma.L2R60PublisherOpenedPayload

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| The actual resolved opening payload for a fresh publisher: empty view,
||| singleton program, and the original fresh owned table.
public export
publisherOpenedCell : Bool -> Fiber Nat Bool (\_ => Unit) Unit String
publisherOpenedCell key = setFiberLifecycle (freshFiber (publishingRoot key) Root)
  (Reloading [publishingStep key] id EmptyView)
