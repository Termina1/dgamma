module DGamma.L2R35OriginalSupport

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
import DGamma.L2R29Occupancy
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Support
import DGamma.L2R35EdgeFactory
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect an actual occupied cell of the original AB endpoint. No
||| component depends on a provider, and only the attached neutral survives.
export
0 originalCellShape : (n : Nat) -> (fiber : Fiber Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} n (registry (siblingState 14)) = Just fiber) ->
  (dependencies (componentDependencies (fiberComponent fiber)) = [],
   (parent : Nat) -> fiberParent fiber = ChildOf parent -> (parent = 0, n = 3))
originalCellShape n fiber found = pick
  (registryFibers {name = Nat} {key = Bool} {value = \k => Unit} {world = Unit} {error = String}
    (registry (siblingState 14))) cells
  (lookupFiberInRegistryEntries (fst fixtureDictionaries) (registry (siblingState 14)) n fiber found)
  where
    property : Binding Nat (FiberAt Nat Bool (\key => Unit) Unit String) -> Type
    property (Bind actor localFiber) = (dependencies (componentDependencies (fiberComponent localFiber)) = [],
      (parent : Nat) -> fiberParent localFiber = ChildOf parent -> (parent = 0, actor = 3))
    0 rootCannotBeChild : (actor, parent : Nat) -> Root {name = Nat} = ChildOf parent -> (parent = 0, actor = 3)
    rootCannotBeChild actor parent prf = case prf of Refl impossible
    readParent : Parent Nat -> Nat
    readParent Root = 0
    readParent (ChildOf p) = p
    0 childParentExact : (parent : Nat) -> ChildOf (the Nat 0) = ChildOf parent -> (parent = 0, the Nat 3 = 3)
    childParentExact parent prf = (sym (cong readParent prf), Refl)
    0 cells : All property (registryFibers {name = Nat} {key = Bool} {value = \k => Unit} {world = Unit} {error = String}
      (registry (siblingState 14)))
    cells = (Refl, rootCannotBeChild 5) :: (Refl, rootCannotBeChild 4) ::
      (Refl, childParentExact) :: (Refl, rootCannotBeChild 0) :: []
    0 pick : (entries : List (Binding Nat (FiberAt Nat Bool (\key => Unit) Unit String))) ->
      (0 shapes : All property entries) -> (0 present : Elem (Bind n fiber) entries) ->
      (dependencies (componentDependencies (fiberComponent fiber)) = [],
       (parent : Nat) -> fiberParent fiber = ChildOf parent -> (parent = 0, n = 3))
    pick [] [] present = absurd present
    pick (_ :: rest) (here :: _) Here = here
    pick (_ :: rest) (_ :: later) (There present) = pick rest later present

||| Complete inversion of Equation 62 on the original AB endpoint. In
||| particular, a provision declaration alone does not give a precedence edge.
export
0 originalSiblingEdgeOnly : {from, to : Nat} ->
  SupportEdge (fst fixtureDictionaries) (siblingState 14) from to -> (from = 0, to = 3)
originalSiblingEdgeOnly {to} (SupportPrecedence edge) = absurd
  (replace {p = Elem (edgeKey edge)}
    (fst (originalCellShape to (consumerFiber edge) (consumerFound edge))) (consumerDeclares edge))
originalSiblingEdgeOnly {to} (SupportParent edge) =
  snd (originalCellShape to (childFiber edge) (childFound edge)) _ (childParent edge)

||| The one possible edge actually exists, by the occupied neutral cell
||| of the AB endpoint. This is not an edge inferred from support enumeration.
export
0 originalSiblingActualEdge : SupportEdge (fst fixtureDictionaries) (siblingState 14) 0 3
originalSiblingActualEdge = SupportParent
  (MkParentSupportEdge (freshFiber (siblingProgram []) (ChildOf 0)) Refl Refl)
