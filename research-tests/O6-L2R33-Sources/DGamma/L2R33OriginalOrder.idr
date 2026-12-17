module DGamma.L2R33OriginalOrder

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R29Occupancy
import DGamma.L2R32OriginalSupport
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Computation of the least support at the real R27 endpoint. Inactive
||| freshly inserted roots can be supported: they are not discarded here.
public export
0 registeredSupportSet : supportSet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (registeredState 12) = [0,4,5]
registeredSupportSet = Refl

||| Every present fiber, including inactive leaves, has zero dependencies.
export
0 originalEndpointNoDependencies : (n : Nat) -> (fiber : Fiber Nat Bool (\k => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} n (registry (registeredState 12)) = Just fiber) ->
  dependencies (componentDependencies (fiberComponent fiber)) = []
originalEndpointNoDependencies n fiber found = select
  (registryFibers {name = Nat} {key = Bool} {value = \k => Unit} {world = Unit} {error = String} (registry (registeredState 12))) allEmpty
  (lookupFiberInRegistryEntries (fst fixtureDictionaries) (registry (registeredState 12)) n fiber found)
  where
    property : Binding Nat (FiberAt Nat Bool (\k => Unit) Unit String) -> Type
    property (Bind _ f) = dependencies (componentDependencies (fiberComponent f)) = []
    0 allEmpty : All property (registryFibers {name = Nat} {key = Bool} {value = \k => Unit} {world = Unit} {error = String} (registry (registeredState 12)))
    allEmpty = Refl :: Refl :: Refl :: []
    0 select : (entries : List (Binding Nat (FiberAt Nat Bool (\k => Unit) Unit String))) ->
      (0 ok : All property entries) -> (0 present : Elem (Bind n fiber) entries) ->
      dependencies (componentDependencies (fiberComponent fiber)) = []
    select [] [] present = absurd present
    select (_ :: rest) (here :: later) Here = here
    select (_ :: rest) (_ :: later) (There present) = select rest later present

||| Refute either form of Equation-62 edge at this original endpoint.
export
0 registeredNoSupportEdge : {from, to : Nat} ->
  SupportEdge (fst fixtureDictionaries) (registeredState 12) from to -> Void
registeredNoSupportEdge {to} (SupportPrecedence edge) =
  absurd (replace {p = Elem (edgeKey edge)}
    (originalEndpointNoDependencies to (consumerFiber edge) (consumerFound edge)) (consumerDeclares edge))
registeredNoSupportEdge {to} (SupportParent edge) = case
  trans (sym (originalEndpointLookupsAreRoots to (childFiber edge) (childFound edge))) (childParent edge) of
    Refl impossible

||| Construct the paper's order record at the actual original endpoint.
||| Every nonempty support path would exhibit a forbidden first edge.
export
0 registeredLinearizes : LinearizesSupport Nat Bool Unit String (\k => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredState 12) [0,4,5]
registeredLinearizes = MkLinearizesSupport unique sound complete noPaths
  where
    0 unique : UniqueKeys (the (List Nat) [0,4,5])
    unique = UniqueCons (\p => zeroAbsent p) (UniqueCons (\p => fourAbsent p) (UniqueCons absurd UniqueNil))
      where
        zeroAbsent : Not (Elem (the Nat 0) [4,5])
        zeroAbsent Here impossible
        zeroAbsent (There Here) impossible
        zeroAbsent (There (There p)) = absurd p
        fourAbsent : Not (Elem (the Nat 4) [5])
        fourAbsent Here impossible
        fourAbsent (There p) = absurd p
    0 sound : (n : Nat) -> Elem n [0,4,5] ->
      isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n (registeredState 12) = True
    sound n present = pick [0,4,5] (Refl :: Refl :: Refl :: []) present
      where
        0 pick : (xs : List Nat) ->
          All (\m => isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} m (registeredState 12) = True) xs ->
          Elem n xs -> isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n (registeredState 12) = True
        pick [] [] witness = absurd witness
        pick (_ :: rest) (yes :: later) Here = yes
        pick (_ :: rest) (_ :: later) (There witness) = pick rest later witness
    0 fromList : (n : Nat) -> listMember @{fst fixtureDictionaries} n [0,4,5] = True -> Elem n [0,4,5]
    fromList 0 present = Here
    fromList 1 present = absurd present
    fromList 2 present = absurd present
    fromList 3 present = absurd present
    fromList 4 present = There Here
    fromList 5 present = There (There Here)
    fromList (S (S (S (S (S (S n)))))) present = absurd present
    0 complete : (n : Nat) ->
      isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n (registeredState 12) = True -> Elem n [0,4,5]
    complete n present = fromList n (replace {p = \support => listMember @{fst fixtureDictionaries} n support = True} registeredSupportSet present)
    0 noPaths : (lower, upper : Nat) -> SupportPath (fst fixtureDictionaries) (registeredState 12) lower upper ->
      Elem lower [0,4,5] -> Elem upper [0,4,5] -> BeforeIn lower upper [0,4,5]
    noPaths lower upper (SupportPathOne edge) _ _ = void (registeredNoSupportEdge edge)
    noPaths lower upper (SupportPathMore edge _) _ _ = void (registeredNoSupportEdge edge)
