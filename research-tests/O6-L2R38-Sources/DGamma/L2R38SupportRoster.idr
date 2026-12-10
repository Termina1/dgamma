module DGamma.L2R38SupportRoster

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35EdgeFactory
import DGamma.L2R35OriginalSupport
import DGamma.L2R36SupportAtCell
import DGamma.L2R38ExtendedSupport
import DGamma.L2R38Root45Cells
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply one checked support observation to a physical roster query.
||| The Child3 branch checks support of its own parent in the same cut.
export
0 supportAtRoot45Member : (end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : Root45Cells end) -> (n : Nat) -> (0 at : Elem n [0,3,4,5]) ->
  isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n end = True
supportAtRoot45Member end cells _ Here = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 0 end
  (siblingFrame 3) Root (otherAfter45 cells 0 not03 not04 not05) Refl Refl Refl
  where
    0 not03 : Not (the Nat 0 = 3)
    not03 Refl impossible
    0 not04 : Not (the Nat 0 = 4)
    not04 Refl impossible
    0 not05 : Not (the Nat 0 = 5)
    not05 Refl impossible
supportAtRoot45Member end cells _ (There Here) = trans
  (computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 3 end
    (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
    (ChildOf 0) (activeChild3 cells) Refl Refl Refl)
  parentHere
  where
    0 not03 : Not (the Nat 0 = 3)
    not03 Refl impossible
    0 not04 : Not (the Nat 0 = 4)
    not04 Refl impossible
    0 not05 : Not (the Nat 0 = 5)
    not05 Refl impossible
    0 parentHere : isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 0 end = True
    parentHere = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 0 end
      (siblingFrame 3) Root (otherAfter45 cells 0 not03 not04 not05) Refl Refl Refl
supportAtRoot45Member end cells _ (There (There Here)) = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 4 end
  (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView)) Root (activeRoot4 cells) Refl Refl Refl
supportAtRoot45Member end cells _ (There (There (There Here))) = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 5 end
  (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView)) Root (activeRoot5 cells) Refl Refl Refl
supportAtRoot45Member end cells _ (There (There (There (There noMember)))) = absurd noMember

||| Actual absence, including the two removed children, excludes every
||| other supported name on this extended endpoint.
export
0 root45SupportComplete : (end : SystemState Nat Bool (\k => Unit) Unit String) ->
  (0 cells : Root45Cells end) -> (n : Nat) ->
  isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n end = True -> Elem n [0,3,4,5]
root45SupportComplete end cells 0 supported = Here
root45SupportComplete end cells 1 supported = absurd
  (trans (sym (computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries) 1 end
    (otherAfter45 cells 1 notThree notFour notFive))) supported)
  where
    0 notThree : Not (the Nat 1 = 3)
    notThree Refl impossible
    0 notFour : Not (the Nat 1 = 4)
    notFour Refl impossible
    0 notFive : Not (the Nat 1 = 5)
    notFive Refl impossible
root45SupportComplete end cells 2 supported = absurd
  (trans (sym (computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries) 2 end
    (otherAfter45 cells 2 notThree notFour notFive))) supported)
  where
    0 notThree : Not (the Nat 2 = 3)
    notThree Refl impossible
    0 notFour : Not (the Nat 2 = 4)
    notFour Refl impossible
    0 notFive : Not (the Nat 2 = 5)
    notFive Refl impossible
root45SupportComplete end cells 3 supported = There Here
root45SupportComplete end cells 4 supported = There (There Here)
root45SupportComplete end cells 5 supported = There (There (There Here))
root45SupportComplete end cells (S (S (S (S (S (S k)))))) supported = absurd
  (trans (sym (computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries) (S (S (S (S (S (S k)))))) end
    (otherAfter45 cells (S (S (S (S (S (S k)))))) notThree notFour notFive))) supported)
  where
    0 notThree : Not (S (S (S (S (S (S k))))) = 3)
    notThree Refl impossible
    0 notFour : Not (S (S (S (S (S (S k))))) = 4)
    notFour Refl impossible
    0 notFive : Not (S (S (S (S (S (S k))))) = 5)
    notFive Refl impossible

||| Recompute all state-dependent fields of Eq-62 on the extended cut.
||| The only reused item from the old order is its list uniqueness.
export
0 root45Linearizes : (end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : Root45Cells end) ->
  LinearizesSupport Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) end [0,3,4,5]
root45Linearizes end cells = MkLinearizesSupport (orderUnique originalSiblingLinearizes)
  (\n, member => supportAtRoot45Member end cells n member)
  (root45SupportComplete end cells) ordered
  where
    0 apart : Not (the Nat 3 = 0)
    apart Refl impossible
    0 edgeOnly : {from, to : Nat} -> SupportEdge (fst fixtureDictionaries) end from to -> (from = 0, to = 3)
    edgeOnly {to} (SupportPrecedence edge) = absurd
      (replace {p = Elem (edgeKey edge)}
        (fst (root45CellShape cells to (consumerFiber edge) (consumerFound edge))) (consumerDeclares edge))
    edgeOnly {to} (SupportParent edge) =
      snd (root45CellShape cells to (childFiber edge) (childFound edge)) _ (childParent edge)
    0 align : {low, high : Nat} -> (low = 0, high = 3) -> BeforeIn low high [0,3,4,5]
    align {low} {high} (earlier, later) = replace {p = \first => BeforeIn first high [0,3,4,5]} (sym earlier)
      (replace {p = \second => BeforeIn 0 second [0,3,4,5]} (sym later) (BeforeHere Here))
    0 ordered : (low, high : Nat) -> SupportPath (fst fixtureDictionaries) end low high ->
      Elem low [0,3,4,5] -> Elem high [0,3,4,5] -> BeforeIn low high [0,3,4,5]
    ordered low high path _ _ = align (singletonSupportPath apart edgeOnly path)
