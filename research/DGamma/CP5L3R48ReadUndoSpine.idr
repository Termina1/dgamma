module DGamma.CP5L3R48ReadUndoSpine

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48ActiveTail
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R48ClassifyInstalledAction
import DGamma.CP5L3R48DivertUnloads
import DGamma.CP5L3R48InstalledAction
import DGamma.CP5L3R48LeaveUnloads
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48NoUnloadingSuffix
import DGamma.CP5L3R48ReadCheckedAdvance
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the installed physical suffix from the actual Reloading lookup.
||| No extra action word or phase control is supplied. The fold ends in a
||| literal lookup with the very accumulator indexed by the native spine.
public export
0 l3r48ReadUndoSpine :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} ->
  InstalledTrace name key world error value nameEq keyEq actor tape ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  lookupFiber @{nameEq} actor (registry first) = Just (MkFiber component parent bit table (Reloading remaining accum view)) ->
  (endFiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry finalState) = Just endFiber -> isActive (fiberLifecycle endFiber) = True ->
  (endUndo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
   endBit : Bool ** endTable : OwnedTable key value (componentProvisions component) **
   (L3R48UndoSpine nameEq keyEq actor component view tape remaining accum endUndo,
    lookupFiber @{nameEq} actor (registry finalState) = Just (MkFiber component parent endBit endTable (Active endUndo view))))
l3r48ReadUndoSpine _ _ _ (InstalledEnd _) _ _ _ _ _ _ _ found _ endFound endActive =
  case justInjective (trans (sym found) endFound) of Refl => void (uninhabited endActive)
l3r48ReadUndoSpine nameEq keyEq actor (InstalledStep {first} {middle} action tag checked _ source later)
    component parent bit table accum view remaining found endFiber endFound endActive =
  case l3r48ClassifyInstalledAction nameEq keyEq actor first middle action tag checked source (installedTraceStart later) of
    L3R48Foreign distinct =>
      case l3r48ReadUndoSpine nameEq keyEq actor later component parent bit table accum view remaining
        (trans (l3r48CheckedForeignLookup nameEq keyEq actor first middle action tag checked distinct) found) endFiber endFound endActive of
        (lastUndo ** lastBit ** lastTable ** (spine, lastFound)) =>
          (lastUndo ** lastBit ** lastTable ** (L3R48SpineFrame nameEq keyEq actor component view (Left distinct) spine, lastFound))
    L3R48Retire =>
      case l3r48ReadUndoSpine nameEq keyEq actor later component parent True table accum view remaining
        (l3r48CheckedRetireLookup nameEq keyEq actor first middle tag
          (MkFiber component parent bit table (Reloading remaining accum view)) found checked) endFiber endFound endActive of
        (lastUndo ** lastBit ** lastTable ** (spine, lastFound)) =>
          (lastUndo ** lastBit ** lastTable ** (L3R48SpineFrame nameEq keyEq actor component view (Right Refl) spine, lastFound))
    L3R48Divert => void (l3r48NoUnloadingSuffix nameEq keyEq actor later endFiber endFound endActive
      (l3r48DivertUnloads nameEq keyEq actor first middle tag checked))
    L3R48Leave => void (l3r48NoUnloadingSuffix nameEq keyEq actor later endFiber endFound endActive
      (l3r48LeaveUnloads nameEq keyEq actor first middle tag checked))
    L3R48Advance =>
      case advanceRead (l3r48ReadCheckedAdvance nameEq keyEq actor first middle tag
        component parent bit table accum view remaining found checked) of
        Left (_, unloads) => void (l3r48NoUnloadingSuffix nameEq keyEq actor later endFiber endFound endActive unloads)
        Right (Left (Refl, Refl, ready)) =>
          case l3r48ActiveTail nameEq keyEq actor later component parent bit table accum view ready endFiber endFound endActive of
            (lastBit ** lastFound) => (accum ** lastBit ** table **
              (L3R48SpineEmptyFinish nameEq keyEq actor component view checked found ready
                (L3R48SpineDone nameEq keyEq actor component view later ready lastFound), lastFound))
        Right (Right (step ** rest ** yielded ** (Refl, Left finish@(_, _, ready)))) =>
          case l3r48ActiveTail nameEq keyEq actor later component parent bit (localTable (stageAfter yielded))
            (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view ready endFiber endFound endActive of
            (lastBit ** lastFound) => case finish of
              (Refl, _, _) => (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded) **
                lastBit ** localTable (stageAfter yielded) **
                (L3R48SpineYield nameEq keyEq actor component view
                  (MkL3R48NativeYield parent bit table tag checked Refl found yielded (Left finish))
                  (L3R48SpineDone nameEq keyEq actor component view later ready lastFound), lastFound))
        Right (Right (step ** rest ** yielded ** (Refl, Right iter@(_ ** _ ** (_, _, resumes))))) =>
          case l3r48ReadUndoSpine nameEq keyEq actor later component parent bit (localTable (stageAfter yielded))
            (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view rest resumes endFiber endFound endActive of
            (lastUndo ** lastBit ** lastTable ** (spine, lastFound)) =>
              (lastUndo ** lastBit ** lastTable ** (L3R48SpineYield nameEq keyEq actor component view
                (MkL3R48NativeYield parent bit table tag checked Refl found yielded (Right iter)) spine, lastFound))
