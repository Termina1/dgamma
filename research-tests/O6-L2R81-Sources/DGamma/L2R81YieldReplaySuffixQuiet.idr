module DGamma.L2R81YieldReplaySuffixQuiet

import Data.Fin
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72RestoredPassage
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76FrameSuffixGrammar
import DGamma.L2R76SuffixFrameRequests
import DGamma.L2R81FrameReplayQuiet

%default total
%unbound_implicits off

||| Restrict only the reached post-Remove suffix to its inherited native
||| Root/Retire actions; this does not classify the packet's Remove.
export
0 yieldReplaySuffixQuiet :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (past : Transitions first (replayedEnd (mixedCoreRest one))) -> (seed : Component Bool (\_ => Unit) Unit String) ->
  ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past (replayedTape (mixedSuffix one))
yieldReplaySuffixQuiet {actual} one past seed = frameReplayQuiet (fst fixtureDictionaries) (snd fixtureDictionaries) seed
  past (replayedTape (mixedSuffix one))
  (replace {p = All (\sig => SnapshotSuffixAction (fst sig))}
    (trans (suffixFrameRequests (suffixNativeFrames (restoredSquare actual))) (sym (replayedRequests (mixedSuffix one))))
    (frameSuffixGrammar (suffixNativeFrames (restoredSquare actual))))
