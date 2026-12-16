module DGamma.L2R35ReachedNeutral

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35AdmittedRoute
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the scheduler-produced snapshot and the real native route monitor
||| to replay the actual AB Child3 pair. The BA endpoint belongs to replay.
export
0 replayReachedNeutral : (destination : SystemState Nat Bool (\key => Unit) Unit String) ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] destination) ->
  (0 braid : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
    (appendTransitions siblingPrefix (releaseRouteTrace route))) ->
  EmptyLeafReplay (fst fixtureDictionaries) (snd fixtureDictionaries) [3] destination
    (earlyApplicationFinal originalNeutralFinish)
replayReachedNeutral destination route braid = replayEmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries)
  originalNeutralPair destination (braidSnapshot braid)
  (releaseCheckCut (fst fixtureDictionaries) (snd fixtureDictionaries) route (checkedTransitionTargetValid (siblingEdge 9)))
