module DGamma.L2R36SupportOrder

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35EdgeFactory
import DGamma.L2R35OriginalSupport
import DGamma.L2R36SiblingCells
import DGamma.L2R36SupportAtCell
import DGamma.L2R36SupportGraph
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Construct support of each surviving name on the post-Finish endpoint.
||| Child3 uses support of the actual retained parent cell; it is not
||| merely among the installed names or taken from an earlier order.
export
0 finishedSiblingSupport : (end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : SiblingFinishedCells end) ->
  All (\n => isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n end = True) [0,3,4,5]
finishedSiblingSupport end cells = atZero :: child :: atFour :: atFive :: []
  where
    0 zeroApart : Not (the Nat 0 = 3)
    zeroApart Refl impossible
    0 fourApart : Not (the Nat 4 = 3)
    fourApart Refl impossible
    0 fiveApart : Not (the Nat 5 = 3)
    fiveApart Refl impossible
    0 atZero : isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 0 end = True
    atZero = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 0 end
      (siblingFrame 3) Root (otherFinishedCell cells 0 zeroApart) Refl Refl Refl
    0 child : isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 3 end = True
    child = trans (computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 3 end
      (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
      (ChildOf 0) (finishedChildCell cells) Refl Refl Refl) atZero
    0 atFour : isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 4 end = True
    atFour = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 4 end
      (freshFiber (anchorComponent True) Root) Root (otherFinishedCell cells 4 fourApart) Refl Refl Refl
    0 atFive : isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 5 end = True
    atFive = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 5 end
      (freshFiber (anchorComponent False) Root) Root (otherFinishedCell cells 5 fiveApart) Refl Refl Refl

||| Complete coverage of the support order. Removed siblings and every
||| name beyond the concrete roster are absent on the real endpoint.
export
0 finishedSiblingSupportComplete : (end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : SiblingFinishedCells end) -> (n : Nat) ->
  isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n end = True ->
  Elem n [0,3,4,5]
finishedSiblingSupportComplete end cells 0 supported = Here
finishedSiblingSupportComplete end cells 1 supported = absurd
  (trans (sym (computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries) 1 end
    (otherFinishedCell cells 1 distinct))) supported)
  where
    0 distinct : Not (the Nat 1 = 3)
    distinct Refl impossible
finishedSiblingSupportComplete end cells 2 supported = absurd
  (trans (sym (computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries) 2 end
    (otherFinishedCell cells 2 distinct))) supported)
  where
    0 distinct : Not (the Nat 2 = 3)
    distinct Refl impossible
finishedSiblingSupportComplete end cells 3 supported = There Here
finishedSiblingSupportComplete end cells 4 supported = There (There Here)
finishedSiblingSupportComplete end cells 5 supported = There (There (There Here))
finishedSiblingSupportComplete end cells (S (S (S (S (S (S k)))))) supported = absurd
  (trans (sym (computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries)
    (S (S (S (S (S (S k)))))) end (otherFinishedCell cells _ distinct))) supported)
  where
    0 distinct : Not (S (S (S (S (S (S k))))) = 3)
    distinct Refl impossible

||| Nonvacuous production linearization *after* the actual Finish. Only
||| the state-independent uniqueness of the literal order is reused from
||| R35 L6; soundness, completeness and precedence are all recomputed here.
export
0 finishedSiblingLinearizes : (end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : SiblingFinishedCells end) ->
  LinearizesSupport Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    end [0,3,4,5]
finishedSiblingLinearizes end cells = MkLinearizesSupport (orderUnique originalSiblingLinearizes)
  (\n, member => pick [0,3,4,5] (finishedSiblingSupport end cells) member)
  (finishedSiblingSupportComplete end cells) ordered
  where
    0 pick : {n : Nat} -> (order : List Nat) ->
      (0 supported : All (\k => isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} k end = True) order) ->
      (0 member : Elem n order) -> isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n end = True
    pick [] [] member = absurd member
    pick (_ :: rest) (current :: _) Here = current
    pick (_ :: rest) (_ :: following) (There member) = pick rest following member
    0 apart : Not (the Nat 3 = 0)
    apart Refl impossible
    0 align : {low, high : Nat} -> (low = 0, high = 3) -> BeforeIn low high [0,3,4,5]
    align {low} {high} (lower, upper) = replace {p = \lo => BeforeIn lo high [0,3,4,5]} (sym lower)
      (replace {p = \hi => BeforeIn 0 hi [0,3,4,5]} (sym upper) (BeforeHere Here))
    0 ordered : (low, high : Nat) -> SupportPath (fst fixtureDictionaries) end low high ->
      Elem low [0,3,4,5] -> Elem high [0,3,4,5] -> BeforeIn low high [0,3,4,5]
    ordered low high path _ _ = align (singletonSupportPath apart (finishedSiblingEdgeOnly cells) path)
