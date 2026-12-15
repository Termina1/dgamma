module DGamma.L2R81MixedYieldQuietExtension

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R26WordBirth
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72RestoredPassage
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R79OneCutChildInsert
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80MixedYieldSplit
import DGamma.L2R81YieldLifeQuiet

%default total
%unbound_implicits off

||| A quiet extension on the literal k=1 tape, starting before Child5
||| Insert. The reached Remove (not a grammar tag) supplies quietness.
export
0 mixedYieldQuietExtension :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries)
    (passagePrefix (reachedPassage actual)) (mixedPacketTape one)
mixedYieldQuietExtension {actual} one recorded = case oneCutChildInsert actual (mixedCut one) of
  (child ** (exact, label, _)) => MkQuietExtension (following child) (nativeTrailOfChain (following child))
    (mixedYieldSplit one child exact) (quiet child label)
  where
    0 following : Transition (oldFamily actual 0) (segmentState (mixedCut one)) ->
      Transitions (oldFamily actual 0) (replayedEnd (mixedSuffix one))
    following child = MoreTransitions child (MoreTransitions (mixedRootEdge one)
      (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one))))

    0 childQuiet : (child : Transition (oldFamily actual 0) (segmentState (mixedCut one))) ->
      (0 label : transitionAction child = OInsert 5 (ChildOf 2) (smallComponent False)) ->
      (seed : Component Bool (\_ => Unit) Unit String) ->
      ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) seed (oldFamily actual 0) (transitionAction child) = False
    childQuiet child label seed = rewrite label in Refl

    0 quiet : (child : Transition (oldFamily actual 0) (segmentState (mixedCut one))) ->
      (0 label : transitionAction child = OInsert 5 (ChildOf 2) (smallComponent False)) ->
      (seed : Component Bool (\_ => Unit) Unit String) ->
      ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed (passagePrefix (reachedPassage actual)) (following child)
    quiet child label seed = NativeCutStep (childQuiet child label seed) (NativeCutStep Refl
      (yieldLifeQuiet one recorded
        (appendTransitions (appendTransitions (passagePrefix (reachedPassage actual)) (MoreTransitions child NoTransitions))
          (MoreTransitions (mixedRootEdge one) NoTransitions)) seed))
