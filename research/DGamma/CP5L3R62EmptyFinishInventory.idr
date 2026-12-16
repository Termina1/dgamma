module DGamma.CP5L3R62EmptyFinishInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R58EmptyFinishProjection
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62CarryInstalled
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62ReadEmptyFinishRow
import DGamma.CP5L3R62ReadRunningBlock
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Integrate only the actual empty Finish. As no head was consumed, the
||| recorded program count and word are kept, and the same undo becomes Active.
public export
0 l3r62EmptyFinishInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (0 source : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading [] undo view))) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LFinishTag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag checked) NoTransitions)) letters
l3r62EmptyFinishInventory nameEq keyEq actor {first} {before} {afterState} {last} {whole} physical {component} {parent} {bit} {table} {undo} {view}
    source checked remaining split previous =
  l3r62FrameInventory nameEq keyEq physical (LAdvance actor) LFinishTag checked remaining split (rewrite source in Refl) related own previous
  where
    0 related : EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
    related = l3r58EmptyFinishProjection nameEq keyEq actor checked source

    0 own : {selected : List (L3R61Forward whole)} -> L3R62ActorAt nameEq keyEq actor whole physical selected ->
      L3R62ActorAt nameEq keyEq actor whole
        (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag checked) NoTransitions)) selected
    own {selected} observed = case l3r62ReadRunningBlock source observed of
      (stamp ** consumed ** (program, count, _, block)) => l3r62CarryInstalled stamp block (LAdvance actor) LFinishTag checked
        (l3r62ReadEmptyFinishRow nameEq keyEq actor before afterState component parent bit table undo view source checked)
        (L3R62Active component selected (trans count (sym (cong length (trans program (appendNilRightNeutral consumed))))))
        (L3R56Bridge related L3R56Stay)
