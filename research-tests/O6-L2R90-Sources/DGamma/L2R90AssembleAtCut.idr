module DGamma.L2R90AssembleAtCut

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R71PacketSquare
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ReachedPacket
import DGamma.L2R72ReachedSuffix
import DGamma.L2R72RestoredPassage
import DGamma.L2R90CutRestoration

%default total
%unbound_implicits off

||| Assemble the two reached replays directly, using the physical cut
||| prefix in MkPacketPassage and its count in MkCutRestoration. This
||| does not compare the result with the historical opaque assembler.
export
assembleAtCut :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early)) ->
  (packet : ReachedPacket early) ->
  (suffix : ReachedSuffix (fst fixtureDictionaries) (snd fixtureDictionaries) (afterActionOccurrence birth) (childRemoved packet)) ->
  CutRestoration run root comp cut (suffixEnd suffix)
assembleAtCut {first} {last} {run} root comp birth cut old early inserted packet suffix =
  MkCutRestoration
    (MkRestoredPassage oldStates newStates passage originalExact Refl Refl
      (packetSquare oldStates newStates passage (actionAfterState birth) (checkedLateRoot old)
        (afterActionOccurrence birth) (suffixOriginalTrail suffix) Refl (suffixFrames suffix)))
    (cutCount cut)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    oldStates : Nat -> St
    oldStates = packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old) (oldRetired old) (actionBeforeState birth)

    newStates : Nat -> St
    newStates = packetStates early (childBorn packet) (actorOpened packet) (actorFinished packet) (childRetired packet) (childRemoved packet)

    lateEdge : Transition (actionBeforeState birth) (actionAfterState birth)
    lateEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert root Root comp) OInsertTag (checkedLateRoot old)

    passage : PacketPassage oldStates newStates first last (suffixEnd suffix)
    passage = MkPacketPassage (originalPacket old) (reachedPacket packet) (cutPrefix cut) (originalPrefixTrail old)
      root comp inserted (MoreTransitions lateEdge (afterActionOccurrence birth))
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (actionBeforeState birth) lateEdge
        (afterActionOccurrence birth) (suffixOriginalTrail suffix))
      (suffixRun suffix) (suffixRestoredTrail suffix) (nativeActionWord (suffixOriginalTrail suffix))
      Refl (sym (suffixWordMatch suffix)) (originalInitialValid old) (rootNotPacketActor old)

    0 originalExact : oldPacketTape oldStates newStates passage = run
    originalExact = trans (sym (appendTransitionsAssociative (cutPrefix cut)
      (assembledTrace (assembleCoreNative oldStates (originalPacket old))) (MoreTransitions lateEdge (afterActionOccurrence birth))))
      (trans (cong2 (\prior, edge => appendTransitions prior (MoreTransitions edge (afterActionOccurrence birth)))
        (trans (cong (appendTransitions (cutPrefix cut)) (exactCrossing old)) (cutSplit cut)) (exactLateRoot old))
        (actionOccurrenceDecomposition birth))
