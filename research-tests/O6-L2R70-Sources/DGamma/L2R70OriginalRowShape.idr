module DGamma.L2R70OriginalRowShape

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R53Publisher
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R70LiveEndpointRow
import DGamma.L2R70OriginalEndpointRows
import DGamma.L2R70PresentInOriginalOrder

%default total
%unbound_implicits off

||| Inspect arbitrary native present rows, not just rows already assumed
||| supported. Child3 is the only child; only Root6 consumes a key, and
||| only Root5 can declare False.
export
0 originalRowShape : {state : SystemState Nat Bool (\_ => Unit) Unit String} -> (rows : OriginalEndpointRows state) ->
  (n : Nat) -> (cell : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : lookupFiber @{fst fixtureDictionaries} n (registry state) = Just cell) ->
  ((parent : Nat) -> fiberParent cell = ChildOf parent -> (parent = 0, n = 3),
   (k : Bool) -> Elem k (dependencies (componentDependencies (fiberComponent cell))) -> (n = 6, k = False),
   Elem False (dependencies (componentProvisions (fiberComponent cell))) -> n = 5)
originalRowShape {state} rows n cell actual = select [0,3,5,6,8] shapes (presentInOriginalOrder rows n cell actual) cell actual
  where
    FiberRow : Type
    FiberRow = Fiber Nat Bool (\_ => Unit) Unit String

    Claim : Nat -> Type
    Claim actor = (row : FiberRow) -> lookupFiber @{fst fixtureDictionaries} actor (registry state) = Just row ->
      ((parent : Nat) -> fiberParent row = ChildOf parent -> (parent = 0, actor = 3),
       (k : Bool) -> Elem k (dependencies (componentDependencies (fiberComponent row))) -> (actor = 6, k = False),
       Elem False (dependencies (componentProvisions (fiberComponent row))) -> actor = 5)

    0 select : {wanted : Nat} -> (keys : List Nat) -> (0 cases : All Claim keys) -> (0 at : Elem wanted keys) -> Claim wanted
    select [] [] at = absurd at
    select (_ :: _) (here :: _) Here = here
    select (_ :: rest) (_ :: later) (There at) = select rest later at

    0 specialize : {actor : Nat} -> {rooted : Parent Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
      (entry : LiveEndpointRow state actor rooted comp) ->
      (0 parentCase : (p : Nat) -> rooted = ChildOf p -> (p = 0, actor = 3)) ->
      (0 depCase : (k : Bool) -> Elem k (dependencies (componentDependencies comp)) -> (actor = 6, k = False)) ->
      (0 provCase : Elem False (dependencies (componentProvisions comp)) -> actor = 5) -> Claim actor
    specialize {rooted} {comp} entry parentCase depCase provCase row found =
      (\p, shape => parentCase p (trans (sym parentExact) shape),
       \k, mem => depCase k (replace {p = \comp => Elem k (dependencies (componentDependencies comp))} componentExact mem),
       \mem => provCase (replace {p = \comp => Elem False (dependencies (componentProvisions comp))} componentExact mem))
      where
        0 same : row = actualRow entry
        same = justInjective (trans (sym found) (actualFound entry))

        0 parentExact : fiberParent row = rooted
        parentExact = trans (cong fiberParent same) (actualParent entry)

        0 componentExact : fiberComponent row = comp
        componentExact = trans (cong fiberComponent same) (actualComponent entry)

    0 noChild : {actor : Nat} -> (p : Nat) -> Root = ChildOf p -> (p = 0, actor = 3)
    noChild p Refl impossible

    parentName : Parent Nat -> Nat
    parentName Root = 0
    parentName (ChildOf p) = p

    0 threeParent : (p : Nat) -> ChildOf (the Nat 0) = ChildOf p -> (p = 0, the Nat 3 = 3)
    threeParent p exact = (sym (cong parentName exact), Refl)

    0 only : {item, singleton : Bool} -> Elem item [singleton] -> item = singleton
    only Here = Refl
    only (There beyond) = absurd beyond

    0 falseNotTrue : (False = True) -> Void
    falseNotTrue Refl impossible

    0 shapes : All Claim (the (List Nat) [0,3,5,6,8])
    shapes = specialize (rowZero rows) noChild (\_, mem => absurd mem) absurd ::
      specialize (rowThree rows) threeParent (\_, mem => absurd mem) absurd ::
      specialize (rowFive rows) noChild (\_, mem => absurd mem) (\_ => Refl) ::
      specialize (rowSix rows) noChild (\_, mem => (Refl, only mem)) absurd ::
      specialize (rowEight rows) noChild (\_, mem => absurd mem) (\mem => void (falseNotTrue (only mem))) :: []
