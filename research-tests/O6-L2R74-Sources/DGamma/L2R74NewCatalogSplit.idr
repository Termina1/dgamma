module DGamma.L2R74NewCatalogSplit

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R20RetireScans
import DGamma.L2R32PrefixCausality
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail

%default total
%unbound_implicits off

||| The actual restored catalog puts the moved Root at the common cut.
||| The crossed packet has no root birth, and the final suffix begins at
||| the exact same physical offset as on the original tape.
export
0 newCatalogSplit :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates first oldEnd newEnd) ->
  scanRootCatalog 0 (restoredPacketTrail oldStates newStates passage) =
    scanRootCatalog 0 (passagePrefixTrail passage) ++
      (MkRootCatalogEntry (transitionCount (passagePrefix passage)) (passageRoot passage) (passageComponent passage) ::
       scanRootCatalog (S (transitionCount (passagePrefix passage) + 5)) (passageNewSuffixTrail passage))
newCatalogSplit oldStates newStates {first} {newEnd} passage =
  trans (overSplit (restoredPacketTape oldStates newStates passage) (restoredPacketTrail oldStates newStates passage)
    (sym (appendTransitionsAssociative (passagePrefix passage) (MoreTransitions early NoTransitions) following)))
    (cong (scanRootCatalog 0 (passagePrefixTrail passage) ++) (cong (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage) ::) tailCatalog))
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 early : Transition (oldStates 0) (newStates 0)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (passageEarlyRoot passage)

    0 core : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit)
      (assembledTrace (assembleCoreNative newStates (passageNewPacket passage)))
    core = assembledTrail (assembleCoreNative newStates (passageNewPacket passage))

    0 following : Transitions (newStates 0) newEnd
    following = appendTransitions (assembledTrace (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffix passage)

    0 suffix : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (MoreTransitions early following)
    suffix = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (oldStates 0) early following
      (appendAvailability core (passageNewSuffixTrail passage))

    0 overSplit : (whole : Transitions first newEnd) ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) whole) ->
      (0 exact : appendTransitions (passagePrefix passage) (MoreTransitions early following) = whole) ->
      scanRootCatalog 0 trail = scanRootCatalog 0 (passagePrefixTrail passage) ++ scanRootCatalog cut suffix
    overSplit _ trail Refl = catalogOnNativeAppend (fst fixtureDictionaries) (snd fixtureDictionaries) (passageComponent passage)
      (passagePrefixTrail passage) suffix trail

    0 tailCatalog : scanRootCatalog (S cut) (appendAvailability core (passageNewSuffixTrail passage)) =
      scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail passage)
    tailCatalog = trans (fst (retireNativeScanAppend (fst fixtureDictionaries) (snd fixtureDictionaries)
      (passageComponent passage) (S cut) 0 core (passageNewSuffixTrail passage)))
      (cong (\off => scanRootCatalog off (passageNewSuffixTrail passage)) (plusCommutative 5 (S cut)))
