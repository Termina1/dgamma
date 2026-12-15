module DGamma.L2R81MixedThreeQuietExtension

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
import DGamma.L2R77MixedThreeFresh
import DGamma.L2R77MixedThreeRead
import DGamma.L2R77MixedSuffixGrammar
import DGamma.L2R78Child5RetiredAtNativeEdge
import DGamma.L2R81FrameReplayQuiet
import DGamma.L2R81QuietExtensionAtMixedCut
import DGamma.L2R81NativeRetireRemoveQuiet

%default total
%unbound_implicits off

||| Read the checked k=3 Retire/Remove continuation. The actual previously
||| reached k=4 validates foreign freshness for the k=3 child readback.
export
0 mixedThreeQuietExtension :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (four : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (three : MixedPacketRead actual (FS (FS FZ))) ->
  QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape three)
mixedThreeQuietExtension {first} four three = quietExtensionAtMixedCut three quiet
  where
    0 quiet : (past : Transitions first (mixedInserted three)) -> (seed : Component Bool (\_ => Unit) Unit String) ->
      ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
        (appendTransitions (replayedTape (mixedCoreRest three)) (replayedTape (mixedSuffix three)))
    quiet past seed = case mixedThreeRead three of
      (_ ** (retire ** (remove ** (exact, rLabel, rTag, dLabel, _)))) => replace
        {p = \core => ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
          (appendTransitions core (replayedTape (mixedSuffix three)))} (sym exact)
        (nativeRetireRemoveQuiet past retire remove seed rLabel dLabel
          (child5RetiredAtNativeEdge retire rLabel rTag (mixedThreeFresh four three))
          (frameReplayQuiet (fst fixtureDictionaries) (snd fixtureDictionaries) seed
            (appendTransitions (appendTransitions past (MoreTransitions retire NoTransitions)) (MoreTransitions remove NoTransitions))
            (replayedTape (mixedSuffix three)) (mixedSuffixGrammar three)))
