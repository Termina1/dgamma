module DGamma.L2R58ExtendWindowCuts

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R39ExtendedWindow
import DGamma.L2R47Order
import DGamma.L2R48BoundWindows
import DGamma.L2R57ExtendedCut

%default total
%unbound_implicits off

||| Append an actual foreign suffix without changing either of the two
||| dependent native cut readbacks. The endpoints stay separately indexed.
export
0 extendWindowAtNativeCuts :
  {0 first, start, finish, cut, end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 actor : Nat} -> {0 oldTape : Transitions first cut} ->
  {0 before : Transitions first start} -> {0 through : Transitions first finish} ->
  (old : WindowAtNativeCuts actor oldTape before through) ->
  (extra : Transitions cut end) ->
  (0 foreign : NoLifecycleBy actor extra) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} actor end = True) ->
  WindowAtNativeCuts actor (appendTransitions oldTape extra) before through
extendWindowAtNativeCuts old extra foreign active =
  MkWindowAtNativeCuts (extendLocatedWindow (placedWindow old) extra Refl foreign active)
    (readsNativeStart old)
    (trans (extendedWindowThroughCut (placedWindow old) extra Refl foreign active)
      (readsNativeThrough old))
