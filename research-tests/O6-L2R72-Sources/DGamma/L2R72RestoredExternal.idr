module DGamma.L2R72RestoredExternal

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72CommonExternalPrefix
import DGamma.L2R72CrossedCoreExternal
import DGamma.L2R72NativeSuffixExternal
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72OwnedCoreNoExternal
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage

%default total
%unbound_implicits off

||| Whole production external-order relation on the original input and
||| exactly the replayed output. The original decomposition is certified
||| in B18; each crossed core and each suffix control is classified natively.
export
0 restoredExternal : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  SameExternalOrchestration (fst fixtureDictionaries) run (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
restoredExternal (MkRestoredPassage oldStates newStates passage originalExact rootExact compExact square) =
  replace {p = \old => SameExternalOrchestration (fst fixtureDictionaries) old (restoredPacketTape oldStates newStates passage)}
    originalExact (replace {p = \new => SameExternalOrchestration (fst fixtureDictionaries) (oldPacketTape oldStates newStates passage) new}
      (sym (appendTransitionsAssociative (passagePrefix passage) (MoreTransitions early NoTransitions)
        (appendTransitions (assembledTrace newCore) (passageNewSuffix passage)))) originalSide)
  where
    0 oldCore : CoreNativeRun oldStates
    oldCore = assembleCoreNative oldStates (passageOldPacket passage)

    0 newCore : CoreNativeRun newStates
    newCore = assembleCoreNative newStates (passageNewPacket passage)

    0 early : Transition (oldStates 0) (newStates 0)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (passageEarlyRoot passage)

    0 late : Transition (oldStates 5) (lateRootState square)
    late = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (nativeLateRoot square)

    0 originalSide : SameExternalOrchestration (fst fixtureDictionaries) (oldPacketTape oldStates newStates passage)
      (appendTransitions (passagePrefix passage) (MoreTransitions early (appendTransitions (assembledTrace newCore) (passageNewSuffix passage))))
    originalSide = replace {p = \tail => SameExternalOrchestration (fst fixtureDictionaries)
      (appendTransitions (passagePrefix passage) (appendTransitions (assembledTrace oldCore) tail))
      (appendTransitions (passagePrefix passage) (MoreTransitions early (appendTransitions (assembledTrace newCore) (passageNewSuffix passage))))}
      (nativeSuffixSplit square)
      (commonExternalPrefix (fst fixtureDictionaries) (passagePrefix passage)
        (appendTransitions (assembledTrace oldCore) (MoreTransitions late (oldRemainder square)))
        (MoreTransitions early (appendTransitions (assembledTrace newCore) (passageNewSuffix passage)))
        (crossedCoreExternal (fst fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
          (assembledTrace oldCore) (assembledTrace newCore)
          (ownedCoreNoExternal (fst fixtureDictionaries) (assembledActorOnly oldCore))
          (ownedCoreNoExternal (fst fixtureDictionaries) (assembledActorOnly newCore))
          late early Refl Refl (RootInsertStep Refl) (RootInsertStep Refl) (oldRemainder square) (passageNewSuffix passage)
          (nativeSuffixExternal (fst fixtureDictionaries) (snd fixtureDictionaries) (suffixNativeFrames square) (localCoreRootSquare square))))
