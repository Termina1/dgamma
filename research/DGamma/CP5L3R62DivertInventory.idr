module DGamma.CP5L3R62DivertInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP4DeletionSelectedForeignLifecycleDivert
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62CarryRunningToUnload
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Explicit LDivert is a real no-push control edge, separate from either
||| form of LAdvance to Divert. Read both actor rows on the checked edge.
public export
0 l3r62DivertInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LDivert actor) before = Just (tag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LDivert actor) tag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LDivert actor) tag checked) NoTransitions)) letters
l3r62DivertInventory {name} {key} {world} {error} {value} nameEq keyEq actor
    {before = MkSystemState ambient rows} {afterState} physical tag checked remaining split previous =
  case foreignDivertPlanView nameEq keyEq actor ambient rows tag afterState
      (checkedActionProjects nameEq keyEq (LDivert actor) (MkSystemState ambient rows) afterState tag checked) of
    MkLocatedForeignDivertPlanView owner found native => case foreignDivertReplayData native of
      MkForeignDivertReplayData component parent bit table residual undo view sourceShape _ _ afterShape =>
        case actualTransitionEffectFrame nameEq keyEq (LDivert actor) tag (MkSystemState ambient rows) afterState checked of
          MkActualEffectFrame (PartialDefined related) =>
            l3r62FrameInventory nameEq keyEq physical (LDivert actor) tag checked remaining split Refl related
              (l3r62CarryRunningToUnload nameEq keyEq actor (LDivert actor) tag checked (trans found (cong Just sourceShape))
                (trans (sym (cong (\state => lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry state)) afterShape))
                  (lookupReplacedFiber @{nameEq} actor owner (MkFiber component parent bit table (Unloading undo view Nothing)) rows found)) related) previous
