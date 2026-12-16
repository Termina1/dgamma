module DGamma.L2R71PacketFinishShapes

import Data.DPair
import Data.List
import Data.List.Elem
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
import DGamma.L2R71InactiveInsertFrame
import DGamma.L2R71PairedFinishShape
import DGamma.L2R71PacketFinishQueries
import DGamma.L2R71CapabilityPointwise
import DGamma.L2R71ViewPointwise

%default total
%unbound_implicits off

||| Use the same begun object at the two real Finish sources. The two
||| pointwise scans and both actual checked Finish edges determine one
||| finished payload; Unit ambient is used only to fit the L2R15 interface.
export
0 packetFinishShapes : (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates initial oldFinal newFinal) ->
  (actor, begun : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (0 occupied : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry (oldStates 0)) = Just actor) ->
  (left : NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LBegin 2) (oldStates 1) LBeginTag
    (MkRuntimeSnapshot (worldState (oldStates 1)) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (oldStates 1)))))) ->
  (right : NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LBegin 2) (newStates 1) LBeginTag
    (MkRuntimeSnapshot (worldState (newStates 1)) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (newStates 1)))))) ->
  (finished : Fiber Nat Bool (\_ => Unit) Unit String **
    (NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 2) (oldStates 2) LFinishTag
      (MkRuntimeSnapshot (worldState (oldStates 2)) (replaceEntries @{fst fixtureDictionaries} 2 finished (bindings (registry (oldStates 2))))),
     NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 2) (newStates 2) LFinishTag
      (MkRuntimeSnapshot (worldState (newStates 2)) (replaceEntries @{fst fixtureDictionaries} 2 finished (bindings (registry (newStates 2)))))))
packetFinishShapes oldStates newStates passage actor begun occupied left right =
  case inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (passageRoot passage)
    (\same => passageForeign passage (sym same)) Root (passageComponent passage)
    (oldStates 0) (newStates 0) actor (passageEarlyRoot passage) of
    (_, afterRoot, _) =>
      case packetFinishQueries oldStates newStates passage begun left right of
        (providers, values) => finish (oldStates 2) (newStates 2) (oldStates 3) (newStates 3)
          (openedLookup (registry (oldStates 1)) (registry (oldStates 2))
            (trans (childLookup (oldStates 0) (oldStates 1) (insertEdge (passageOldPacket passage))) occupied)
            (cong snapshotBindings (nativeActionShapeSnapshot (oldStates 2) (beginEdge (passageOldPacket passage)) left)))
          (openedLookup (registry (newStates 1)) (registry (newStates 2))
            (trans (childLookup (newStates 0) (newStates 1) (insertEdge (passageNewPacket passage))) (trans afterRoot occupied))
            (cong snapshotBindings (nativeActionShapeSnapshot (newStates 2) (beginEdge (passageNewPacket passage)) right)))
          (targetFromProvider begun (registry (oldStates 2)) (registry (newStates 2)) providers)
          (\view => capabilityPointwise (fst fixtureDictionaries) (snd fixtureDictionaries)
            (registry (newStates 2)) (registry (oldStates 2)) values
            (dependencies (componentDependencies (fiberComponent begun))) view)
          (finishEdge (passageOldPacket passage)) (finishEdge (passageNewPacket passage))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    0 childLookup : (a, b : St) ->
      (0 actual : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (OInsert 5 (ChildOf 2) (smallComponent False)) a = Just (OInsertTag, b)) ->
      lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry b) = lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry a)
    childLookup a b actual = case inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2 5
      (\same => case same of Refl impossible) (ChildOf 2) (smallComponent False) a b actor actual of
      (_, stable, _) => stable

    0 openedLookup : (before, after : Cells) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 before = Just actor) ->
      (0 observed : bindings after = replaceEntries @{fst fixtureDictionaries} 2 begun (bindings before)) ->
      lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 after = Just begun
    openedLookup (MkCoeffectContext entries _) (MkCoeffectContext later _) found observed =
      trans (cong (lookupEntries @{fst fixtureDictionaries} 2) observed)
        (lookupReplaceEntries @{fst fixtureDictionaries} 2 actor begun entries found)

    0 targetFromProvider : (row : Fiber Nat Bool (\_ => Unit) Unit String) -> (a, b : Cells) ->
      (0 providers : (k : Bool) -> providerOf @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} k b =
        providerOf @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} k a) ->
      targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} row b =
      targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} row a
    targetFromProvider (MkFiber comp home False table life) a b providers =
      viewPointwise (fst fixtureDictionaries) (snd fixtureDictionaries) b a providers (dependencies (componentDependencies comp))
    targetFromProvider (MkFiber comp home True table life) a b providers = Refl

    0 finish : (a, b, afterA, afterB : St) ->
      (0 oldFound : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry a) = Just begun) ->
      (0 newFound : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry b) = Just begun) ->
      (0 targetFrame : targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} begun (registry b) =
        targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} begun (registry a)) ->
      (0 capabilityFrame : (view : View Nat (dependencies (componentDependencies (fiberComponent begun)))) ->
        resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
          (dependencies (componentDependencies (fiberComponent begun))) view (registry b) =
        resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
          (dependencies (componentDependencies (fiberComponent begun))) view (registry a)) ->
      (0 oldChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) a = Just (LFinishTag, afterA)) ->
      (0 newChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) b = Just (LFinishTag, afterB)) ->
      (finished : Fiber Nat Bool (\_ => Unit) Unit String **
        (NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) a LFinishTag
           (MkRuntimeSnapshot (worldState a) (replaceEntries @{fst fixtureDictionaries} 2 finished (bindings (registry a)))),
         NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) b LFinishTag
           (MkRuntimeSnapshot (worldState b) (replaceEntries @{fst fixtureDictionaries} 2 finished (bindings (registry b))))))
    finish (MkSystemState () a) (MkSystemState () b) afterA afterB oldFound newFound targetFrame capabilityFrame oldChecked newChecked =
      case pairedFinishShape (fst fixtureDictionaries) (snd fixtureDictionaries) 2 () a b begun oldFound newFound
        targetFrame capabilityFrame afterA afterB oldChecked newChecked of
        (() ** finished ** (oldShape, newShape)) => (finished ** (oldShape, newShape))
