module DGamma.L2R81MixedTwoQuietExtension

import Data.DPair
import Data.Fin
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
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
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R77MixedSuffixGrammar
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78ReadFinishNeighbors
import DGamma.L2R78RetainedFinish
import DGamma.L2R78FinishRemoveSources
import DGamma.L2R81FrameReplayQuiet
import DGamma.L2R81QuietExtensionAtMixedCut
import DGamma.L2R81NativeRetireRemoveQuiet

%default total
%unbound_implicits off

||| Follow the actual k=2 Finish/Retire/Remove. Its Remove observation
||| comes from the checked neighbor square and its real Retire target.
export
0 mixedTwoQuietExtension :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  (two : MixedPacketRead actual (FS FZ)) -> (retained : RetainedFinish (mixedCoreRest two)) ->
  QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape two)
mixedTwoQuietExtension {first} three two retained = quietExtensionAtMixedCut two (quiet (readFinishNeighbors three two))
  where
    0 finishQuiet : (neighbors : FinishNeighbors three two) -> (seed : Component Bool (\_ => Unit) Unit String) ->
      ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) seed (mixedInserted two) (transitionAction (finishRight neighbors)) = False
    finishQuiet neighbors seed = rewrite rightFinishLabel neighbors in Refl

    0 quiet : (neighbors : FinishNeighbors three two) -> (past : Transitions first (mixedInserted two)) ->
      (seed : Component Bool (\_ => Unit) Unit String) ->
      ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
        (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two)))
    quiet neighbors past seed = replace {p = \core => ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
        (appendTransitions core (replayedTape (mixedSuffix two)))} (sym (rightNativeCore neighbors))
      (NativeCutStep (finishQuiet neighbors seed)
        (nativeRetireRemoveQuiet (appendTransitions past (MoreTransitions (finishRight neighbors) NoTransitions))
          (retireRight neighbors) (removeRight neighbors) seed (rightRetireLabel neighbors) (rightRemoveLabel neighbors)
          (snd (finishRemoveSources neighbors retained))
          (frameReplayQuiet (fst fixtureDictionaries) (snd fixtureDictionaries) seed
            (appendTransitions (appendTransitions (appendTransitions past (MoreTransitions (finishRight neighbors) NoTransitions))
              (MoreTransitions (retireRight neighbors) NoTransitions)) (MoreTransitions (removeRight neighbors) NoTransitions))
            (replayedTape (mixedSuffix two)) (mixedSuffixGrammar two))))
