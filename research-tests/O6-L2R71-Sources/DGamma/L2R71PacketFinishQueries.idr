module DGamma.L2R71PacketFinishQueries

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
import DGamma.L2R71FreshReplacementQueries

%default total
%unbound_implicits off

||| The actual Begin targets are the actual Finish sources. Their provider
||| order and committed values agree by a virtual common actor replacement
||| followed by the same native inactive insertions, not by state equality.
export
0 packetFinishQueries : (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates initial oldFinal newFinal) ->
  (begun : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (left : NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LBegin 2) (oldStates 1) LBeginTag
    (MkRuntimeSnapshot (worldState (oldStates 1)) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (oldStates 1)))))) ->
  (right : NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LBegin 2) (newStates 1) LBeginTag
    (MkRuntimeSnapshot (worldState (newStates 1)) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (newStates 1)))))) ->
  ((wanted : Bool) -> providerOf @{fst fixtureDictionaries} @{snd fixtureDictionaries}
     {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} wanted (registry (newStates 2)) =
   providerOf @{fst fixtureDictionaries} @{snd fixtureDictionaries}
     {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} wanted (registry (oldStates 2)),
   (provider : Nat) -> (wanted : Bool) -> valueFromProvider @{fst fixtureDictionaries} @{snd fixtureDictionaries}
     {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} provider wanted (registry (newStates 2)) =
   valueFromProvider @{fst fixtureDictionaries} @{snd fixtureDictionaries}
     {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} provider wanted (registry (oldStates 2)))
packetFinishQueries oldStates newStates passage begun left right =
  case freshReplacementQueries (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (passageRoot passage)
    (\same => passageForeign passage (sym same)) Root (passageComponent passage) (oldStates 0) (newStates 0) begun
    (passageEarlyRoot passage) (replaced (oldStates 0)) (replaced (newStates 0))
    (replacedRows (registry (oldStates 0))) (replacedRows (registry (newStates 0))) of
    (rootProvider, rootValue) =>
      case freshReplacementQueries (fst fixtureDictionaries) (snd fixtureDictionaries) 2 5
        childForeign (ChildOf 2) (smallComponent False) (oldStates 0) (oldStates 1) begun
        (insertEdge (passageOldPacket passage)) (replaced (oldStates 0)) (registry (oldStates 2))
        (replacedRows (registry (oldStates 0))) (cong snapshotBindings
          (nativeActionShapeSnapshot (oldStates 2) (beginEdge (passageOldPacket passage)) left)) of
        (oldProvider, oldValue) =>
          case freshReplacementQueries (fst fixtureDictionaries) (snd fixtureDictionaries) 2 5
            childForeign (ChildOf 2) (smallComponent False) (newStates 0) (newStates 1) begun
            (insertEdge (passageNewPacket passage)) (replaced (newStates 0)) (registry (newStates 2))
            (replacedRows (registry (newStates 0))) (cong snapshotBindings
              (nativeActionShapeSnapshot (newStates 2) (beginEdge (passageNewPacket passage)) right)) of
            (newProvider, newValue) =>
              (\k => trans (newProvider k) (trans (rootProvider k) (sym (oldProvider k))),
               \provider, k => trans (newValue provider k) (trans (rootValue provider k) (sym (oldValue provider k))))
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    0 childForeign : Not (the Nat 2 = 5)
    childForeign Refl impossible

    0 replaced : SystemState Nat Bool (\_ => Unit) Unit String -> Cells
    replaced s = replaceBinding @{fst fixtureDictionaries} 2 begun (registry s)

    0 replacedRows : (cells : Cells) -> bindings (replaceBinding @{fst fixtureDictionaries} 2 begun cells) =
      replaceEntries @{fst fixtureDictionaries} 2 begun (bindings cells)
    replacedRows (MkCoeffectContext entries _) = Refl
