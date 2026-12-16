module DGamma.L2R108ChildGuardsUnderRoot

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R86OverlayLookup
import DGamma.L2R86RootOverlay
import DGamma.L2R108EmptyPayload
import DGamma.L2R108ChildSourceGuards

%default total
%unbound_implicits off

||| Carry the actual chosen child source observations through the observed Root
||| insertion. Its only added declaration comparison uses the real empty
||| chosen child key list, not equality to another component.
export
0 childGuardsUnderRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, chosen, root : name) ->
  (moving, child : Component key value world error) ->
  (source, born, early : SystemState name key value world error) ->
  (0 notChild : Not (root = chosen)) -> (0 notOwner : Not (root = owner)) -> (0 empty : EmptyPayload child) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) source = Just (OInsertTag, born)) ->
  (0 overlay : runtimeSnapshot early = rootOverlay root moving (runtimeSnapshot source)) ->
  (lookupFiber @{ne} {name} {key} {world} {error} {value} chosen (registry early) = Nothing,
   (parentPresent @{ne} {name} {key} {world} {error} {value} (ChildOf owner) (registry early) &&
    provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
      (componentProvisions child) (bindings (registry early))) = True)
childGuardsUnderRoot {name} {key} {world} {error} {value} ne ke owner chosen root moving child (MkSystemState ambient cells) born early notChild notOwner empty actual overlay =
  case childSourceGuards ne ke owner chosen child (MkSystemState ambient cells) born actual of
    (absent, guards) =>
      (trans (overlayLookup ne chosen root (\same => notChild (sym same)) moving (MkSystemState ambient cells) early overlay) absent,
       rewrite parentSame in rewrite provisionsSame in guards)
  where
    0 parentSame : parentPresent @{ne} {name} {key} {world} {error} {value}
      (ChildOf owner) (registry early) = parentPresent @{ne} {name} {key} {world} {error}
        {value} (ChildOf owner) cells
    parentSame = cong isJust (overlayLookup ne owner root (\same => notOwner (sym same)) moving (MkSystemState ambient cells) early overlay)

    0 scan : List (Binding name (FiberAt name key value world error)) -> Bool
    scan = provisionsDisjointFrom @{ke} (componentProvisions child)

    0 noOverlap : provisionOverlap @{ke} (componentProvisions child) (componentProvisions moving) = False
    noOverlap = cong (any (\k => elemDec @{ke} k (dependencies (componentProvisions moving)))) (noDeclarations empty)

    0 provisionsSame : scan (bindings (registry early)) = scan (bindings cells)
    provisionsSame = trans (cong scan (cong snapshotBindings overlay)) (rewrite noOverlap in Refl)
