module DGamma.L2R74NewQuietExtension

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R74QuietExtension
import DGamma.L2R74NewQuietCuts

%default total
%unbound_implicits off

||| Only reassociate the runtime tape's native append at its checked Root.
||| This keeps the actual prefix, packet, replayed suffix and all states.
export
newQuietExtension :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual))
    (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
newQuietExtension {newEnd} (MkRestoredPassage oldStates newStates passage _ _ _ square) =
  MkQuietExtension (MoreTransitions early following)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (oldStates 0) early following
      (appendAvailability (assembledTrail (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffixTrail passage)))
    (sym (appendTransitionsAssociative (passagePrefix passage) (MoreTransitions early NoTransitions) following))
    (newQuietCuts oldStates newStates passage square)
  where
    early : Transition (oldStates 0) (newStates 0)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (passageEarlyRoot passage)

    following : Transitions (newStates 0) newEnd
    following = appendTransitions (assembledTrace (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffix passage)
