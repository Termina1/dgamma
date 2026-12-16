module DGamma.L2R100GlobalPacketOccurrence

import Data.DPair
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R61PrependLocatedActionCount
import DGamma.L2R100AppendAfterOccurrence

%default total
%unbound_implicits off

||| Lift an actual local packet occurrence through its common prefix and
||| actual reached suffix, proving its physical whole-tape coordinate.
export
0 globalPacketOccurrence : {0 a, b, c, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 action : Action Nat Bool (\_ => Unit) Unit String} -> {0 packet : Transitions b c} ->
  (past : Transitions a b) -> (site : LocatedActionOccurrence action packet) -> (tail : Transitions c z) ->
  (global : LocatedActionOccurrence action (appendTransitions past (appendTransitions packet tail)) **
    locatedActionOrdinal global = transitionCount past + locatedActionOrdinal site)
globalPacketOccurrence past site tail =
  case appendAfterOccurrence site tail of
    (extended ** afterCount) => case prependLocatedActionCount past extended of
      (global ** beforeCount) => (global ** trans beforeCount (cong (transitionCount past +) afterCount))
