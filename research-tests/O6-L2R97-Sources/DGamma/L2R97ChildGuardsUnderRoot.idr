module DGamma.L2R97ChildGuardsUnderRoot

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R86OverlayLookup
import DGamma.L2R86RootOverlay
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R97ChildSourceGuards

%default total
%unbound_implicits off

||| Carry the actual Child5 source observations through the observed Root
||| insertion. Its only added declaration comparison uses the real empty
||| Child5 key list, not equality to another component.
export
0 childGuardsUnderRoot : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  (source, born, early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notChild : Not (root = 5)) -> (0 notOwner : Not (root = 2)) -> (0 empty : EmptyChildPayload child) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) source = Just (OInsertTag, born)) ->
  (0 overlay : runtimeSnapshot early = rootOverlay root moving (runtimeSnapshot source)) ->
  (lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry early) = Nothing,
   (parentPresent @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (ChildOf 2) (registry early) &&
    provisionsDisjointFrom @{ke} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (componentProvisions child) (bindings (registry early))) = True)
childGuardsUnderRoot ne ke root moving child (MkSystemState ambient cells) born early notChild notOwner empty actual overlay =
  case childSourceGuards ne ke child (MkSystemState ambient cells) born actual of
    (absent, guards) =>
      (trans (overlayLookup ne 5 root (\same => notChild (sym same)) moving (MkSystemState ambient cells) early overlay) absent,
       rewrite parentSame in rewrite provisionsSame in guards)
  where
    0 parentSame : parentPresent @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (ChildOf 2) (registry early) = parentPresent @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} (ChildOf 2) cells
    parentSame = cong isJust (overlayLookup ne 2 root (\same => notOwner (sym same)) moving (MkSystemState ambient cells) early overlay)

    0 scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = provisionsDisjointFrom @{ke} (componentProvisions child)

    0 noOverlap : provisionOverlap @{ke} (componentProvisions child) (componentProvisions moving) = False
    noOverlap = cong (any (\k => elemDec @{ke} k (dependencies (componentProvisions moving)))) (noChildDeclarations empty)

    0 provisionsSame : scan (bindings (registry early)) = scan (bindings cells)
    provisionsSame = trans (cong scan (cong snapshotBindings overlay)) (rewrite noOverlap in Refl)
