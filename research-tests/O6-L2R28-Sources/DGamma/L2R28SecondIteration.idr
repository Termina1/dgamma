module DGamma.L2R28SecondIteration

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R27NativeCrossing
import DGamma.L2R27DepartureNative
import DGamma.L2R28IntervalObstruction
import DGamma.L2R28RawSecondHop
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual alternate registries need not be equal constructor values.
export
0 secondHopEndpoint : RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (crossedBState 2) (secondHopState True)
secondHopEndpoint = MkRegistryExtensional Refl agree
  where
    0 agree : (wanted : Nat) ->
      lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (crossedBState 2)) =
      lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (secondHopState True))
    agree 0 = Refl
    agree 1 = Refl
    agree 2 = Refl
    agree 3 = Refl
    agree 4 = Refl
    agree 5 = Refl
    agree (S (S (S (S (S (S later)))))) = Refl
