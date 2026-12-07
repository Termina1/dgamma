module DGamma.L2R18PacketLifecycle

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5L2R1ChildRelocation
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R14ActionShapes
import DGamma.L2R15LocalSquareProduction
import DGamma.L2R18LifecycleShapes
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Shared payload is derived from the known dependency-free, empty-program
||| actor. False names Begin's output; True names the empty terminal output.
public export
quietPacketPayload : Bool -> Fiber Nat Bool (\key => Unit) Unit String
quietPacketPayload False = setFiberLifecycle (freshFiber (smallComponent False) Root)
  (Reloading [] id EmptyView)
quietPacketPayload True = setFiberLifecycle
  (setFiberLifecycle (freshFiber (smallComponent False) Root) (Reloading [] id EmptyView))
  (Active id EmptyView)

||| The quiet actor's clean inactive phase and empty view reduce on ANY
||| registry in which the source lookup identifies this fiber.
export
0 quietPacketBeginRaw : (source : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} 2 (registry source) = Just (freshFiber (smallComponent False) Root)) ->
  applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) source = Just (LBeginTag,
    MkSystemState (worldState source) (replaceBinding @{fst fixtureDictionaries} 2 (quietPacketPayload False) (registry source)))
quietPacketBeginRaw source found = nativeBeginRawAtFound (fst fixtureDictionaries) (snd fixtureDictionaries)
  2 source (freshFiber (smallComponent False) Root) EmptyView found Refl Refl

||| The actual Begin installs the very fiber needed by the empty Finish.
||| No post-Begin lookup or snapshot is passed as a premise.
export
0 quietPacketLookupAfterBegin : (source, target : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} 2 (registry source) = Just (freshFiber (smallComponent False) Root)) ->
  (0 actual : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LBegin 2) source = Just (LBeginTag, target)) ->
  lookupFiber @{fst fixtureDictionaries} 2 (registry target) = Just (quietPacketPayload False)
quietPacketLookupAfterBegin source target found actual =
  trans (cong (\state => lookupFiber @{fst fixtureDictionaries} 2 (registry state))
    (cong snd (justInjective (trans (sym (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 2) source target LBeginTag actual)) (quietPacketBeginRaw source found)))))
    (ownReplacement (registry source) found)
  where
    0 ownReplacement : (fibers : Registry Nat Bool (\key => Unit) Unit String) ->
      (0 present : lookupFiber @{fst fixtureDictionaries} 2 fibers = Just (freshFiber (smallComponent False) Root)) ->
      lookupFiber @{fst fixtureDictionaries} 2 (replaceBinding @{fst fixtureDictionaries} 2 (quietPacketPayload False) fibers) =
        Just (quietPacketPayload False)
    ownReplacement (MkCoeffectContext entries unique) present = lookupReplaceEntries @{fst fixtureDictionaries}
      2 (freshFiber (smallComponent False) Root) (quietPacketPayload False) entries present

||| The two exact replacement shapes on one side of the quiet packet.
public export
record QuietPacketSideShapes (states : Nat -> SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkQuietPacketSideShapes
  0 quietBeginShape : NativeActionShape Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LBegin 2) (states 1) LBeginTag
    (MkRuntimeSnapshot (worldState (states 1))
      (replaceEntries @{fst fixtureDictionaries} 2 (quietPacketPayload False) (bindings (registry (states 1)))))
  0 quietFinishShape : NativeActionShape Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LAdvance 2) (states 2) LFinishTag
    (MkRuntimeSnapshot (worldState (states 2))
      (replaceEntries @{fst fixtureDictionaries} 2 (quietPacketPayload True) (bindings (registry (states 2)))))

||| From a single BEFORE-packet lookup and the actual child-5/Begin/Finish
||| edges, produce both shapes. Foreign insertion preserves actor2, and the
||| later Finish-source lookup comes from Begin rather than a second premise.
export
0 quietSideShapesFromPacket : (states : Nat -> SystemState Nat Bool (\key => Unit) Unit String) ->
  (packet : CoreNativePacket states) ->
  (0 initialActor : lookupFiber @{fst fixtureDictionaries} 2 (registry (states 0)) =
    Just (freshFiber (smallComponent False) Root)) -> QuietPacketSideShapes states
quietSideShapesFromPacket states packet initialActor = MkQuietPacketSideShapes
  (nativeReplacementFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (LBegin 2) LBeginTag
    (states 1) (states 2) (quietPacketPayload False) (beginEdge packet)
    (quietPacketBeginRaw (states 1) afterChild))
  (nativeReplacementFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (LAdvance 2) LFinishTag
    (states 2) (states 3) (quietPacketPayload True) (finishEdge packet)
    (nativeEmptyFinishRawAtFound (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (states 2)
      (quietPacketPayload False) id EmptyView
      (quietPacketLookupAfterBegin (states 1) (states 2) afterChild (beginEdge packet)) Refl Refl))
  where
    0 afterChild : lookupFiber @{fst fixtureDictionaries} 2 (registry (states 1)) = Just (freshFiber (smallComponent False) Root)
    afterChild = trans (childForeignLookupFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2
      (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (insertEdge packet) (\same => case same of Refl impossible)) initialActor

||| All four old/new shapes share the computed quiet payloads. The only
||| additional local hypothesis is the old entry lookup of clean actor2;
||| the actual foreign early root and child inserts transport that lookup.
export
0 quietLifecycleShapesFromPassage :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\key => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\key => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates initial oldFinal newFinal) ->
  (0 initialActor : lookupFiber @{fst fixtureDictionaries} 2 (registry (oldStates 0)) =
    Just (freshFiber (smallComponent False) Root)) ->
  (QuietPacketSideShapes oldStates, QuietPacketSideShapes newStates)
quietLifecycleShapesFromPassage oldStates newStates passage initialActor =
  (quietSideShapesFromPacket oldStates (passageOldPacket passage) initialActor,
   quietSideShapesFromPacket newStates (passageNewPacket passage)
     (trans (childForeignLookupFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2
       (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (passageEarlyRoot passage)
       (\same => passageForeign passage (sym same))) initialActor))

||| Discharge the four lifecycle premises of the inherited square/transport
||| consumer on the quiet-actor subdomain. As before the actual suffix
||| frames are inputs; no local or whole endpoint equality is required.
export
0 quietWholeTransportFromPacket :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\key => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\key => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates initial oldFinal newFinal) ->
  (0 initialActor : lookupFiber @{fst fixtureDictionaries} 2 (registry (oldStates 0)) =
    Just (freshFiber (smallComponent False) Root)) ->
  (lateState : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert (passageRoot passage) Root (passageComponent passage)) (oldStates 5) = Just (OInsertTag, lateState)) ->
  (remainder : Transitions lateState oldFinal) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) remainder) ->
  (0 split : MoreTransitions
    (Fired {before = oldStates 5} {afterState = lateState} (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag late) remainder = passageOldSuffix passage) ->
  (0 frames : NativeSuffixFrames (fst fixtureDictionaries) (snd fixtureDictionaries) remainder (passageNewSuffix passage)) ->
  PacketWholeEndpointTransport oldStates newStates passage
quietWholeTransportFromPacket oldStates newStates passage initialActor lateState late remainder trail split frames =
  case quietLifecycleShapesFromPassage oldStates newStates passage initialActor of
    (oldLife, newLife) => packetWholeTransportFromLifecycleShapes oldStates newStates passage lateState late
      remainder trail split frames (quietPacketPayload False) (quietPacketPayload True)
      (quietBeginShape oldLife, quietFinishShape oldLife) (quietBeginShape newLife, quietFinishShape newLife)
