module DGamma.L2R28InternalObservations

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27License
import DGamma.L2R6Iteration
import DGamma.L2R27Source
import DGamma.L2R28InternalSchedules
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R18NativePassage
import DGamma.L2R19PrefixPhases
import DGamma.L2R10PhaseScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Anchors
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorNative
import DGamma.L2R19PrefixFixtures
import DGamma.L2R11WordInventory
import Data.Bool
import Data.DPair
import Data.List.Quantifiers
import Decidable.Decidable
import Decidable.Equality.Core
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 controlScheduleTrail : (order : Bool) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) (controlScheduleRun order)
controlScheduleTrail order = nativeTrailOfChain (controlScheduleRun order)

||| Exact native action labels after either adjacent internal reordering.
export
0 controlScheduleWords :
  (nativeActionWord (controlScheduleTrail False) = [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3,
    registeredAction 4, registeredAction 5, registeredAction 6, registeredAction 8, registeredAction 7, registeredAction 9, registeredAction 10, registeredAction 11],
   nativeActionWord (controlScheduleTrail True) = [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3,
    registeredAction 4, registeredAction 5, registeredAction 6, registeredAction 8, registeredAction 9, registeredAction 7, registeredAction 10, registeredAction 11])
controlScheduleWords = (Refl, Refl)

||| Both reorders preserve ambient and every exact current actor lookup.
||| No equality of registry constructors or freshness evidence is used.
export
0 controlScheduleEndpoint : (order : Bool) -> RegistryExtensional Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (registeredState 12) (controlScheduleState order 5)
controlScheduleEndpoint False = MkRegistryExtensional Refl matchAB
  where
    0 matchAB : (wanted : Nat) -> lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (registeredState 12)) =
      lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (controlScheduleState False 5))
    matchAB 0 = Refl
    matchAB 1 = Refl
    matchAB 2 = Refl
    matchAB 3 = Refl
    matchAB 4 = Refl
    matchAB 5 = Refl
    matchAB (S (S (S (S (S (S later)))))) = Refl
controlScheduleEndpoint True = MkRegistryExtensional Refl matchBA
  where
    0 matchBA : (wanted : Nat) -> lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (registeredState 12)) =
      lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (controlScheduleState True 5))
    matchBA 0 = Refl
    matchBA 1 = Refl
    matchBA 2 = Refl
    matchBA 3 = Refl
    matchBA 4 = Refl
    matchBA 5 = Refl
    matchBA (S (S (S (S (S (S later)))))) = Refl
