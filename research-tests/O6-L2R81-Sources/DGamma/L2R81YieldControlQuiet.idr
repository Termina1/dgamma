module DGamma.L2R81YieldControlQuiet

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72RestoredPassage
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R78Child5RetiredAtNativeEdge
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79OneBeginControls
import DGamma.L2R81CheckedKeylessRemove
import DGamma.L2R81YieldRetireSource
import DGamma.L2R81YieldReplaySuffixQuiet

%default total
%unbound_implicits off

||| The physical mixed Retire supplies its actual target row to the Remove
||| guard. Its real frame tail continues from the exact post-Remove cut.
export
0 yieldControlQuiet :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (past : Transitions first (retainedFinished recorded)) -> (seed : Component Bool (\_ => Unit) Unit String) ->
  ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
    (appendTransitions (retainedControls recorded) (replayedTape (mixedSuffix one)))
yieldControlQuiet {actual} one recorded past seed = case oneBeginControls one recorded of
  (_ ** (retire ** (remove ** (exact, retireLabel, retireTag, removeLabel, _)))) =>
    replace {p = \tape => ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
      (appendTransitions tape (replayedTape (mixedSuffix one)))} (sym exact)
      (NativeCutStep (retireQuiet retire retireLabel) (NativeCutStep
        (checkedKeylessRemove remove removeLabel (child5RetiredAtNativeEdge retire retireLabel retireTag (yieldRetireSource one recorded)) seed)
        (yieldReplaySuffixQuiet one
          (appendTransitions (appendTransitions past (MoreTransitions retire NoTransitions)) (MoreTransitions remove NoTransitions)) seed)))
  where
    0 retireQuiet : {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (step : Transition a b) ->
      (0 label : transitionAction step = ORetire 5) ->
      ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) seed a (transitionAction step) = False
    retireQuiet step label = rewrite label in Refl
