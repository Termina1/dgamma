module DGamma.L2R51PreparedTotalityBoundary

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R38Root45Cells
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51RootProvisionObstruction

%default total
%unbound_implicits off

||| Both actual extensions expose their own final Root5 lookup from
||| their independent checked lives. Missing provision totality prevents
||| a full ReplayInvariantBundle on either of these precise trace indices.
export
0 siblingPreparedRejectsBundles : (base : SiblingRouteBasis) ->
  (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
  (Not (ReplayInvariantBundle Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) (snd fixtureDictionaries)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)),
   Not (ReplayInvariantBundle Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) (snd fixtureDictionaries)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)))
siblingPreparedRejectsBundles base left right = case observeSiblingLives left (originalBoundaryCells base) of
  (_, _, finalL) => case observeSiblingLives right (returnedBoundaryCells base) of
    (_, _, finalR) =>
      (\bundle => noTotalAtRootFiveSplice (beforeFive (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
          (fiveLife left) finalL (replayTotal bundle),
       \bundle => noTotalAtRootFiveSplice (beforeFive (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)
          (fiveLife right) finalR (replayTotal bundle))
  where
    0 beforeFive : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
      (baseTape : Transitions (siblingState 0) cut) -> (lives : SiblingLives cut) -> Transitions (siblingState 0) (afterFour lives)
    beforeFive baseTape lives = appendTransitions
      (appendTransitions baseTape (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives))
