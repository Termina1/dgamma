module DGamma.CP5L3R29SyncDiscipline

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R15CursorTag
import DGamma.CP5L3R28AgreeCursorHead
import DGamma.CP5L3R29RemoveWord
import DGamma.CP5L3R29RemoveWordDiscipline
import DGamma.CP5L3R29SyncTrace
import DGamma.CP5L3R29TransportStepDiscipline
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Lockstep on any two supplied checked words with a common action prefix.
||| C26 determines the next states and tags, never equates the tapes.
||| Each CP3 proof constructor is rebuilt on the destination native edge.
public export
0 l3r29SyncDiscipline :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {oldEnd, newEnd : SystemState Nat Void (const Unit) Unit Void} ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (lead : List (Action Nat Void (const Unit) Unit Void)) ->
  {suffix : List (Action Nat Void (const Unit) Unit Void)} ->
  L3R29RemoveWord suffix ->
  (old : L3R15Cursor nameEq keyEq lead oldEnd) ->
  (new : L3R15Cursor nameEq keyEq (lead ++ suffix) newEnd) ->
  cutState old = cutState new -> RegistrationDiscipline protocol nameEq (cutTape old) ->
  (L3R29SyncTrace (cutTape old) (cutTape new), RegistrationDiscipline protocol nameEq (cutTape new))
l3r29SyncDiscipline protocol [] removes (MkL3R15Cursor _ _ L3R7CheckedEnd) new _ _ =
  case l3r29RemoveWordDiscipline protocol removes (cutWord new) of
    (removeTail, newDiscipline) => (L3R29SyncEnd removeTail, newDiscipline)
l3r29SyncDiscipline {nameEq} {keyEq} protocol (op :: lead) {suffix} removes
  (MkL3R15Cursor oldBefore _ (L3R7CheckedNext {middle = oldMid} _ oldTag oldChecked _ oldTail oldNative))
  (MkL3R15Cursor newBefore _ (L3R7CheckedNext {middle = newMid} _ newTag newChecked _ newTail newNative))
  starts (RegistrationDisciplineStep _ _ oldHere oldLater) =
    case l3r28AgreeCursorHead
      (MkL3R15Cursor oldBefore _ (L3R7CheckedNext op oldTag oldChecked lead oldTail oldNative))
      (MkL3R15Cursor newBefore _ (L3R7CheckedNext op newTag newChecked (lead ++ suffix) newTail newNative))
      starts of
      (nextStates, tags) => case l3r29SyncDiscipline protocol lead {suffix} removes
        (MkL3R15Cursor oldMid oldTail oldNative) (MkL3R15Cursor newMid newTail newNative)
        nextStates oldLater of
          (sync, newLater) =>
            ( L3R29SyncNext
                (Fired {before = oldBefore} {afterState = oldMid} nameEq keyEq op oldTag oldChecked)
                (Fired {before = newBefore} {afterState = newMid} nameEq keyEq op newTag newChecked)
                oldTail newTail Refl tags sync,
              RegistrationDisciplineStep
                (Fired {before = newBefore} {afterState = newMid} nameEq keyEq op newTag newChecked) newTail
                (l3r29TransportStepDiscipline protocol nameEq op starts sync oldHere) newLater)
