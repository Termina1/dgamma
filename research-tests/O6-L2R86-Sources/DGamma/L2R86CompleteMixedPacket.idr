module DGamma.L2R86CompleteMixedPacket

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75ReplayRequests
import DGamma.L2R75ReplayRejection
import DGamma.L2R75MixedPacketRead
import DGamma.L2R85SuffixCannotReject

%default total
%unbound_implicits off

||| Run the exact restored request suffix at this native core endpoint.
||| R85 C05 rules out refusal, preserving the actual successful continuation.
export
completeMixedPacket :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 same : runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot current) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  CheckedReplay current (nativeRequests (passageNewSuffix (reachedPassage actual)))
completeMixedPacket actual current same valid =
  case replayRequests (fst fixtureDictionaries) (snd fixtureDictionaries) current
    (nativeRequests (passageNewSuffix (reachedPassage actual))) of
    Right suffix => suffix
    Left rejected => void (suffixCannotReject (fst fixtureDictionaries) (snd fixtureDictionaries)
      (suffixNativeFrames (restoredSquare actual)) current same valid rejected)
