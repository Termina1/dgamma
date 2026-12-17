module DGamma.L2R81MixedFourQuietExtension

import Data.DPair
import Data.Fin
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R2SmallStates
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
import DGamma.L2R76MixedRetiredChild
import DGamma.L2R76MixedRemoveRead
import DGamma.L2R77MixedSuffixGrammar
import DGamma.L2R81CheckedKeylessRemove
import DGamma.L2R81FrameReplayQuiet
import DGamma.L2R81QuietExtensionAtMixedCut

%default total
%unbound_implicits off

||| The reached k=4 inserted Root preserves the actual already retired
||| Child5 at the following Remove. Use that source row, not its request.
export
0 mixedFourQuietExtension :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (four : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape four)
mixedFourQuietExtension {first} four = quietExtensionAtMixedCut four quiet
  where
    0 quiet : (past : Transitions first (mixedInserted four)) -> (seed : Component Bool (\_ => Unit) Unit String) ->
      ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
        (appendTransitions (replayedTape (mixedCoreRest four)) (replayedTape (mixedSuffix four)))
    quiet past seed = case mixedRemoveRead four of
      (remove ** (exact, label, _)) => replace
        {p = \core => ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
          (appendTransitions core (replayedTape (mixedSuffix four)))} (sym exact)
        (NativeCutStep (checkedKeylessRemove remove label (mixedRetiredChild four) seed)
          (frameReplayQuiet (fst fixtureDictionaries) (snd fixtureDictionaries) seed
            (appendTransitions past (MoreTransitions remove NoTransitions)) (replayedTape (mixedSuffix four)) (mixedSuffixGrammar four)))
