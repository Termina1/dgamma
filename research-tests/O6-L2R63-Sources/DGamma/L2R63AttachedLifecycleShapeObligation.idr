module DGamma.L2R63AttachedLifecycleShapeObligation

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R14ActionShapes

%default total
%unbound_implicits off

||| Original R15 packet surface without the four supplied lifecycle
||| payload shapes. This type has no inhabitant provided by this shift:
||| a keyless, no-registration singleton is not the attached packet.
public export
AttachedLifecycleShapeObligation : Type
AttachedLifecycleShapeObligation =
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates initial oldFinal newFinal) ->
  (lateRootState : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 lateChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert (passageRoot passage) Root (passageComponent passage)) (oldStates 5) = Just (OInsertTag, lateRootState)) ->
  LocalSquareActionShapes oldStates newStates (passageRoot passage) (passageComponent passage) lateRootState
