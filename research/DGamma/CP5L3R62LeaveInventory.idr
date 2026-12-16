module DGamma.CP5L3R62LeaveInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP4DeletionSelectedForeignLifecycleLeave
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62CarryInstalled
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62ReadActiveBlock
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Move a completed program into the actual Unloading row reached by
||| Leave. Its whole selected word and stored inverse are unchanged.
public export
0 l3r62LeaveInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LLeave actor) before = Just (tag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LLeave actor) tag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LLeave actor) tag checked) NoTransitions)) letters
l3r62LeaveInventory {name} {key} {world} {error} {value} nameEq keyEq actor {first}
    {before = MkSystemState ambient rows} {afterState} {last} {whole} physical tag checked remaining split previous =
  case foreignLeavePlanView nameEq keyEq actor ambient rows tag afterState
      (checkedActionProjects nameEq keyEq (LLeave actor) (MkSystemState ambient rows) afterState tag checked) of
    MkLocatedForeignLeavePlanView owner found native => case foreignLeaveReplayData native of
      MkForeignLeaveReplayData component parent bit table undo view sourceShape _ _ afterShape =>
        case actualTransitionEffectFrame nameEq keyEq (LLeave actor) tag (MkSystemState ambient rows) afterState checked of
          MkActualEffectFrame (PartialDefined related) =>
            l3r62FrameInventory nameEq keyEq physical (LLeave actor) tag checked remaining split Refl related
              (own component (trans found (cong Just sourceShape))
                (trans (sym (cong (\state => lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry state)) afterShape))
                  (lookupReplacedFiber @{nameEq} actor owner (MkFiber component parent bit table (Unloading undo view Nothing)) rows found)) related) previous
  where
    0 own : (component : Component key value world error) -> {parent : Parent name} -> {bit : Bool} ->
      {table : OwnedTable key value (componentProvisions component)} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {view : View name (dependencies (componentDependencies component))} ->
      (0 source : lookupFiber @{nameEq} actor rows = Just (MkFiber component parent bit table (Active undo view))) ->
      (0 dest : lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Unloading undo view Nothing))) ->
      (0 related : EffectStateRelated keyEq (projectEffectState @{nameEq}
        (the (SystemState name key value world error) (MkSystemState ambient rows))) (projectEffectState @{nameEq} afterState)) ->
      {selected : List (L3R61Forward whole)} -> L3R62ActorAt nameEq keyEq actor whole physical selected ->
      L3R62ActorAt nameEq keyEq actor whole
        (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LLeave actor) tag checked) NoTransitions)) selected
    own component source dest related {selected} observed = case l3r62ReadActiveBlock source observed of
      (stamp ** (count, block)) => l3r62CarryInstalled stamp block (LLeave actor) tag checked dest
        (L3R62Unloading component selected (componentProgram component) [] (sym (appendNilRightNeutral (componentProgram component))) count)
        (L3R56Bridge related L3R56Stay)
