module DGamma.L2R71PacketBeginShapes

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R14ActionShapes
import DGamma.L2R71PairedBeginShape
import DGamma.L2R71InactiveInsertFrame

%default total
%unbound_implicits off

||| The early Root and both yielded Child edges are actual native inserts.
||| Frame the actor and view through these THREE edges separately: Root is
||| not at the head of the new Begin registry, because Child was inserted later.
export
0 packetBeginShapes :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates initial oldFinal newFinal) ->
  (actor : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (0 occupied : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry (oldStates 0)) = Just actor) ->
  (begun : Fiber Nat Bool (\_ => Unit) Unit String **
    (NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 2) (oldStates 1) LBeginTag
      (MkRuntimeSnapshot (worldState (oldStates 1)) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (oldStates 1))))),
     NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 2) (newStates 1) LBeginTag
      (MkRuntimeSnapshot (worldState (newStates 1)) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (newStates 1)))))))
packetBeginShapes oldStates newStates passage actor occupied =
  case inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (passageRoot passage)
    (\same => passageForeign passage (sym same)) Root (passageComponent passage)
    (oldStates 0) (newStates 0) actor (passageEarlyRoot passage) of
    (_, rootLookup, rootView) =>
      case childFrame (oldStates 0) (oldStates 1) (insertEdge (passageOldPacket passage)) of
        (_, oldLookup, oldView) =>
          case childFrame (newStates 0) (newStates 1) (insertEdge (passageNewPacket passage)) of
            (_, newLookup, newView) =>
              assemble (oldStates 1) (newStates 1) (oldStates 2) (newStates 2) (trans oldLookup occupied)
                (trans newLookup (trans rootLookup occupied)) (trans newView (trans rootView (sym oldView)))
                (beginEdge (passageOldPacket passage)) (beginEdge (passageNewPacket passage))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 childFrame : (a, b : St) ->
      (0 actual : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (OInsert 5 (ChildOf 2) (smallComponent False)) a = Just (OInsertTag, b)) ->
      (worldState b = worldState a,
       lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry b) = lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry a),
       targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} actor (registry b) =
         targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} actor (registry a))
    childFrame a b actual = inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2 5
      (\same => case same of Refl impossible) (ChildOf 2) (smallComponent False) a b actor actual

    0 assemble : (a, b, afterA, afterB : St) ->
      (0 left : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry a) = Just actor) ->
      (0 right : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry b) = Just actor) ->
      (0 viewFrame : targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} actor (registry b) =
        targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} actor (registry a)) ->
      (0 oldChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) a = Just (LBeginTag, afterA)) ->
      (0 newChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) b = Just (LBeginTag, afterB)) ->
      (begun : Fiber Nat Bool (\_ => Unit) Unit String **
        (NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LBegin 2) a LBeginTag (MkRuntimeSnapshot (worldState a) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry a)))),
         NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LBegin 2) b LBeginTag (MkRuntimeSnapshot (worldState b) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry b))))))
    assemble (MkSystemState leftWorld leftCells) (MkSystemState rightWorld rightCells) afterA afterB left right
      viewFrame oldChecked newChecked = pairedBeginShape (fst fixtureDictionaries) (snd fixtureDictionaries) 2
        leftWorld rightWorld leftCells rightCells actor left right viewFrame afterA afterB oldChecked newChecked
