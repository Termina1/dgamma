module DGamma.L2R74OldQuietExtension

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72RestoredPassage
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R74QuietExtension
import DGamma.L2R74OldQuietCuts

%default total
%unbound_implicits off

||| Use the witness's exact original-tape equation, not an independently
||| reconstructed source run. The two sides use the same passagePrefix.
export
oldQuietExtension :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) run
oldQuietExtension (MkRestoredPassage oldStates newStates passage originalExact _ _ square) =
  MkQuietExtension (appendTransitions (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage))) (passageOldSuffix passage))
    (appendAvailability (assembledTrail (assembleCoreNative oldStates (passageOldPacket passage))) (passageOldSuffixTrail passage))
    originalExact (oldQuietCuts oldStates newStates passage square)
