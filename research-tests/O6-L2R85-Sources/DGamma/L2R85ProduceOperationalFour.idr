module DGamma.L2R85ProduceOperationalFour

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75ReadMixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75ReplayRejection
import DGamma.L2R75ReplayRequests
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75MixedPacketRead
import DGamma.L2R85RunFourCutRoot
import DGamma.L2R85BuildFourCoreReplay
import DGamma.L2R85SuffixCannotReject

%default total
%unbound_implicits off

||| Executable k=4 producer on the restricted admitted macro. Run one Root
||| trial, run and package precisely its checked Remove, then run the
||| exact native suffix requests with no possible refusal. This constructs
||| the R75 read directly, not an equality with tryMixedPacket.
export
produceOperationalFour :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 admitted : AnchoredPacketMacro actual) ->
  MixedPacketRead actual (FS (FS (FS FZ)))
produceOperationalFour actual admitted = atCut (readMixedPacketCut actual (FS (FS (FS FZ))))
  where
    atCut : (cut : MixedPacketCut actual (FS (FS (FS FZ)))) -> MixedPacketRead actual (FS (FS (FS FZ)))
    atCut cut = case runFourCutRoot actual cut of
      Element inserted rootFacts => case buildFourCoreReplay actual cut inserted (snd rootFacts) of
        Element core suffixEntrance => case replayRequests {name = Nat} {key = Bool} {world = Unit} {error = String}
          {value = \_ => Unit} (fst fixtureDictionaries) (snd fixtureDictionaries) (replayedEnd core) (nativeRequests (passageNewSuffix (reachedPassage actual))) of
          Right suffix => MkMixedPacketRead {actual} {slot = FS (FS (FS FZ))}
            cut inserted (fst rootFacts) (snd rootFacts) core suffix
          Left rejected => void (suffixCannotReject (fst fixtureDictionaries) (snd fixtureDictionaries)
            (suffixNativeFrames (restoredSquare actual)) (replayedEnd core)
            (fst suffixEntrance) (snd suffixEntrance) rejected)
