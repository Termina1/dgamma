module DGamma.CP5L3R16InactiveControlView

import DGamma.Calculus
import Data.Maybe

%default total
%unbound_implicits off

||| Read only the fields used by ordinary inactive control; do not identify
||| owned tables, dependent proof tokens, or the two entire registry lists.
public export
l3r16InactiveControlView : Maybe (Fiber Nat Void (const Unit) Unit Void) ->
  Maybe (Component Void (const Unit) Unit Void, Parent Nat, Bool, Bool)
l3r16InactiveControlView = map (\fiber =>
  (fiberComponent fiber, fiberParent fiber, retired fiber, isInactive (fiberLifecycle fiber)))
