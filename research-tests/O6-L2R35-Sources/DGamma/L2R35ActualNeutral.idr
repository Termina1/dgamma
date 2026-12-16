module DGamma.L2R35ActualNeutral

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R34Schedule
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35ReachedNeutral
import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| This is the actual R34 deferRelease return, extended by checked Begin3
||| and Finish3, with the original AB pair and the native AB-to-BA braid
||| retained by the result indices. It does not activate roots 4 or 5.
export
0 actualDeferredNeutral : (destination : SystemState Nat Bool (\key => Unit) Unit String **
  route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] destination **
  (ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
    (appendTransitions siblingPrefix (releaseRouteTrace route)),
   EmptyLeafReplay (fst fixtureDictionaries) (snd fixtureDictionaries) [3] destination
      (earlyApplicationFinal originalNeutralFinish)))
actualDeferredNeutral = case deferredSibling of
  (destination ** route ** braid) => (destination ** route ** (braid, replayReachedNeutral destination route braid))
