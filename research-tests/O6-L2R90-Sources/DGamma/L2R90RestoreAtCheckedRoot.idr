module DGamma.L2R90RestoreAtCheckedRoot

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ReachedPacket
import DGamma.L2R72ReachedSuffix
import DGamma.L2R86RootOverlay
import DGamma.L2R90AssembleAtCut
import DGamma.L2R90CutRestoration
import DGamma.L2R90ReplayOriginalSuffix
import DGamma.L2R90RunOriginalPacketAtRoot
import DGamma.L2R90SuffixEntryAtRemoval

%default total
%unbound_implicits off

||| Restore at this exact already accepted early Insert. The five packet
||| edges and the original suffix are produced once. Success carries the
||| new cut index and the exact ordered final comparison, with no supplied
||| paired success or original/replayed state equality.
export
restoreAtCheckedRoot :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 notChild : Not (root = 5)) -> (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early)) ->
  (destination : SystemState Nat Bool (\_ => Unit) Unit String **
    Subset (CutRestoration run root comp cut destination) (\_ =>
      (runtimeSnapshot last = runtimeSnapshot destination,
       registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} last = True,
       registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} destination = True)))
restoreAtCheckedRoot root comp birth cut old notChild early inserted =
  case runOriginalPacketAtRoot (packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old)
        (oldRetired old) (actionBeforeState birth)) (originalPacket old)
      root comp (rootNotPacketActor old) notChild early inserted of
    Element packet overlay => continue packet (suffixEntryAtRemoval birth old packet overlay)
  where
    continue : (packet : ReachedPacket early) ->
      (0 entry : (runtimeSnapshot (actionAfterState birth) = runtimeSnapshot (childRemoved packet),
        registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (actionAfterState birth) = True,
        registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (childRemoved packet) = True)) ->
      (destination : SystemState Nat Bool (\_ => Unit) Unit String **
        Subset (CutRestoration run root comp cut destination) (\_ =>
          (runtimeSnapshot last = runtimeSnapshot destination,
           registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} last = True,
           registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} destination = True)))
    continue packet entry =
      case replayOriginalSuffix (fst fixtureDictionaries) (snd fixtureDictionaries) (originalSuffixGrammar old)
          (childRemoved packet) (fst entry) (fst (snd entry)) (snd (snd entry)) of
        Element suffix evidence => (suffixEnd suffix **
          Element (assembleAtCut root comp birth cut old early inserted packet suffix) evidence)
