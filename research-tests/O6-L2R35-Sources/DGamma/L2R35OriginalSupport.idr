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

||| The order does not come from enumerating the support fixed point. Its
||| membership is reflected from that set, and every path is classified
||| using the actual edge relation and the distinct endpoints 0 and 3.
export
0 orderFromSiblingSupport : (state : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 members : supportSet @{fst fixtureDictionaries} @{snd fixtureDictionaries} state = [3,0,4,5]) ->
  (0 edgeShape : {from, to : Nat} -> SupportEdge (fst fixtureDictionaries) state from to -> (from = 0, to = 3)) ->
  LinearizesSupport Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) state [0,3,4,5]
orderFromSiblingSupport state members edgeShape = MkLinearizesSupport unique sound complete ordered
  where
    0 absent0 : Not (Elem (the Nat 0) [3,4,5])
    absent0 Here impossible
    absent0 (There Here) impossible
    absent0 (There (There Here)) impossible
    absent0 (There (There (There beyond))) = absurd beyond
    0 absent3 : Not (Elem (the Nat 3) [4,5])
    absent3 Here impossible
    absent3 (There Here) impossible
    absent3 (There (There beyond)) = absurd beyond
    0 absent4 : Not (Elem (the Nat 4) [5])
    absent4 Here impossible
    absent4 (There beyond) = absurd beyond
    0 unique : UniqueKeys (the (List Nat) [0,3,4,5])
    unique = UniqueCons absent0 (UniqueCons absent3 (UniqueCons absent4 (UniqueCons absurd UniqueNil)))
    0 sound : (n : Nat) -> Elem n [0,3,4,5] -> isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n state = True
    sound n occurs = replace {p = \xs => listMember @{fst fixtureDictionaries} n xs = True} (sym members)
      (pick [0,3,4,5] (Refl :: Refl :: Refl :: Refl :: []) occurs)
      where
        0 pick : (xs : List Nat) ->
          All (\m => listMember @{fst fixtureDictionaries} m [3,0,4,5] = True) xs -> Elem n xs ->
          listMember @{fst fixtureDictionaries} n [3,0,4,5] = True
        pick [] [] witness = absurd witness
        pick (_ :: rest) (yes :: _) Here = yes
        pick (_ :: rest) (_ :: later) (There witness) = pick rest later witness
    0 decode : (n : Nat) -> listMember @{fst fixtureDictionaries} n [3,0,4,5] = True -> Elem n [0,3,4,5]
    decode 0 yes = Here
    decode 1 yes = absurd yes
    decode 2 yes = absurd yes
    decode 3 yes = There Here
    decode 4 yes = There (There Here)
    decode 5 yes = There (There (There Here))
    decode (S (S (S (S (S (S n)))))) yes = absurd yes
    0 complete : (n : Nat) -> isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n state = True -> Elem n [0,3,4,5]
    complete n yes = decode n (replace {p = \xs => listMember @{fst fixtureDictionaries} n xs = True} members yes)
    0 ordered : (from, to : Nat) -> SupportPath (fst fixtureDictionaries) state from to ->
      Elem from [0,3,4,5] -> Elem to [0,3,4,5] -> BeforeIn from to [0,3,4,5]
    ordered from to path _ _ = align (singletonSupportPath apart edgeShape path)
      where
        0 apart : Not (the Nat 3 = 0)
        apart Refl impossible
        0 align : (from = 0, to = 3) -> BeforeIn from to [0,3,4,5]
        align (lower, upper) = replace {p = \lo => BeforeIn lo to [0,3,4,5]} (sym lower)
          (replace {p = \hi => BeforeIn 0 hi [0,3,4,5]} (sym upper) (BeforeHere Here))

||| Nonvacuous production linearization at the actual original endpoint.
export
0 originalSiblingLinearizes :
  LinearizesSupport Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (siblingState 14) [0,3,4,5]
originalSiblingLinearizes = orderFromSiblingSupport (siblingState 14) siblingOriginalSupport originalSiblingEdgeOnly
