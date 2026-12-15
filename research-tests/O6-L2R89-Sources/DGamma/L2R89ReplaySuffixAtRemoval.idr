module DGamma.L2R89ReplaySuffixAtRemoval

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ReachedPacket
import DGamma.L2R72ReachedSuffix
import DGamma.L2R72ReplayRootRetireSuffix
import DGamma.L2R89ReachedRemovalValid

%default total
%unbound_implicits off

||| Run the original Root/Retire suffix grammar once, at the exact
||| removed endpoint of the reached packet and with derived validity.
export
replaySuffixAtRemoval :
  {first, last, early : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  {cut : PhysicalCut (beforeActionOccurrence birth) ordinal} ->
  (old : OriginalPacketCut root comp birth cut) -> (packet : ReachedPacket early) ->
  Either Nat (ReachedSuffix (fst fixtureDictionaries) (snd fixtureDictionaries)
    (afterActionOccurrence birth) (childRemoved packet))
replaySuffixAtRemoval birth old packet = replayRootRetireSuffix (fst fixtureDictionaries) (snd fixtureDictionaries)
  (originalSuffixGrammar old) (childRemoved packet) (reachedRemovalValid packet)
