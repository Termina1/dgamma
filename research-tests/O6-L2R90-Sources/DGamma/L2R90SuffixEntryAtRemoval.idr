module DGamma.L2R90SuffixEntryAtRemoval

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ReachedPacket
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R86RootOverlay
import DGamma.L2R89ReachedRemovalValid

%default total
%unbound_implicits off

||| The suffix sources are the actual old late Root target and the actual
||| reached Remove target. Observe ordered rows and world; native checks
||| justify each source's validity, without identifying registry proofs.
export
0 suffixEntryAtRemoval :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  {cut : PhysicalCut (beforeActionOccurrence birth) ordinal} -> (old : OriginalPacketCut root comp birth cut) ->
  {early : SystemState Nat Bool (\_ => Unit) Unit String} -> (packet : ReachedPacket early) ->
  (0 overlay : runtimeSnapshot (childRemoved packet) = rootOverlay root comp (runtimeSnapshot (actionBeforeState birth))) ->
  (runtimeSnapshot (actionAfterState birth) = runtimeSnapshot (childRemoved packet),
   registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (actionAfterState birth) = True,
   registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (childRemoved packet) = True)
suffixEntryAtRemoval {root} {comp} birth old packet overlay =
  (trans (rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) root comp
    (actionBeforeState birth) (actionAfterState birth) OInsertTag (checkedLateRoot old)) (sym overlay),
   checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert root Root comp)
     (actionBeforeState birth) (actionAfterState birth) OInsertTag (checkedLateRoot old),
   reachedRemovalValid packet)
