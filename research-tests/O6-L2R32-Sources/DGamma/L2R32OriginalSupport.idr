module DGamma.L2R32OriginalSupport

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R29Occupancy
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| All current registry cells at the actual R27 registered endpoint are
||| Root. In particular no query can find either removed child there.
export
0 originalEndpointLookupsAreRoots : (n : Nat) -> (fiber : Fiber Nat Bool (\k => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} n (registry (registeredState 12)) = Just fiber) -> fiberParent fiber = Root
originalEndpointLookupsAreRoots n fiber found =
  selection (registryFibers {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} (registry (registeredState 12))) allRoots
    (lookupFiberInRegistryEntries (fst fixtureDictionaries) (registry (registeredState 12)) n fiber found)
  where
    property : Binding Nat (FiberAt Nat Bool (\k => Unit) Unit String) -> Type
    property (Bind _ f) = fiberParent f = Root
    0 allRoots : All property (registryFibers {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} (registry (registeredState 12)))
    allRoots = Refl :: Refl :: Refl :: []
    0 selection : (entries : List (Binding Nat (FiberAt Nat Bool (\k => Unit) Unit String))) ->
      (0 roots : All property entries) -> (0 present : Elem (Bind n fiber) entries) -> fiberParent fiber = Root
    selection [] [] present = absurd present
    selection (_ :: rest) (here :: later) Here = here
    selection (_ :: rest) (_ :: later) (There present) = selection rest later present
