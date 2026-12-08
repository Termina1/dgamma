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
