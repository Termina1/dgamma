module DGamma.CP5L3R60NeutralCheck

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Inventory guard only: this edge contributes no successful iterator head
||| and is not an Unload. A separate exact effect bridge is still required
||| (in particular, Insert/Remove clear a row). `LDivertTag` on LAdvance
||| is neutral here only with a real empty Reloading program.
public export
l3r60NeutralCheck :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  Transition before afterState -> Bool
l3r60NeutralCheck (Fired _ _ (OInsert _ _ _) _ _) = True
l3r60NeutralCheck (Fired _ _ (ORetire _) _ _) = True
l3r60NeutralCheck (Fired _ _ (ORemove _) _ _) = True
l3r60NeutralCheck (Fired _ _ (LBegin _) _ _) = True
l3r60NeutralCheck (Fired _ _ (LDivert _) _ _) = True
l3r60NeutralCheck (Fired _ _ (LLeave _) _ _) = True
l3r60NeutralCheck (Fired _ _ (LUnload _) _ _) = False
l3r60NeutralCheck (Fired _ _ (LAdvance _) LRaiseTag _) = True
l3r60NeutralCheck {name} {key} {world} {error} {value} {before}
    (Fired nameEq _ (LAdvance actor) tag _) = classify tag
  where
    emptyProgram : Bool
    emptyProgram = case lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry before) of
      Nothing => False
      Just fiber => case fiberLifecycle fiber of
        Reloading [] _ _ => True
        _ => False

    classify : RuleTag -> Bool
    classify LDivertTag = emptyProgram
    classify LFinishTag = emptyProgram
    classify _ = False
