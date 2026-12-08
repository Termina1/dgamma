module DGamma.L2R33BlockObservations

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R21Episode
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R33ActivationFixture
import DGamma.L2R33ActivationReplay
import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Installedness is a complete-lookup observation. Observe the shared
||| lookup constructor before simplifying production's case expression.
0 installedBySnapshot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) ->
  (left, right : SystemState name key value world error) ->
  (0 same : runtimeSnapshot left = runtimeSnapshot right) ->
  installedAt @{ne} actor left = installedAt @{ne} actor right
installedBySnapshot {name} {key} {world} {error} {value} ne actor left right same =
  observe (lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry left)) Refl
    (sym (extensionalLookup (snapshotIntoExtensional ne left right same) actor))
  where
    0 observe : (entry : Maybe (Fiber name key value world error)) ->
      (0 foundL : lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry left) = entry) ->
      (0 foundR : lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry right) = entry) ->
      installedAt @{ne} actor left = installedAt @{ne} actor right
    observe Nothing foundL foundR = rewrite foundL in rewrite foundR in Refl
    observe (Just fiber) foundL foundR = rewrite foundL in rewrite foundR in Refl

public export
record LeafBlockObservations {0 source : SystemState Nat Bool (\key => Unit) Unit String}
  (0 ext : LeafActivations source) where
  constructor MkLeafBlockObservations
  0 opened4Installed : installedAt @{fst fixtureDictionaries} 4 (afterBegin4 ext) = True
  0 finished4Installed : installedAt @{fst fixtureDictionaries} 4 (afterFinish4 ext) = True
  0 opened5Installed : installedAt @{fst fixtureDictionaries} 5 (afterBegin5 ext) = True
  0 finished5Installed : installedAt @{fst fixtureDictionaries} 5 (afterFinish5 ext) = True
  0 final0Active : supportedActiveAt @{fst fixtureDictionaries} 0 (afterFinish5 ext) = True
  0 final4Active : supportedActiveAt @{fst fixtureDictionaries} 4 (afterFinish5 ext) = True
  0 final5Active : supportedActiveAt @{fst fixtureDictionaries} 5 (afterFinish5 ext) = True

||| Derived from checked reachability and the exact installed/active cells
||| of the four computed cuts. The caller does not supply these observations.
export
0 observeReachedLeafBlocks : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (replayed : LeafActivationReplay source) -> LeafBlockObservations (leafReplay replayed)
observeReachedLeafBlocks replayed = MkLeafBlockObservations
  (trans (installedBySnapshot (fst fixtureDictionaries) 4 (afterBegin4 (leafReplay replayed)) (activationCut 1) (begin4Snapshot replayed)) Refl)
  (trans (installedBySnapshot (fst fixtureDictionaries) 4 (afterFinish4 (leafReplay replayed)) (activationCut 2) (finish4Snapshot replayed)) Refl)
  (trans (installedBySnapshot (fst fixtureDictionaries) 5 (afterBegin5 (leafReplay replayed)) (activationCut 3) (begin5Snapshot replayed)) Refl)
  (trans (installedBySnapshot (fst fixtureDictionaries) 5 (afterFinish5 (leafReplay replayed)) (activationCut 4) (finish5Snapshot replayed)) Refl)
  (trans (activeByExtensional (fst fixtureDictionaries) 0 observed) Refl)
  (trans (activeByExtensional (fst fixtureDictionaries) 4 observed) Refl)
  (trans (activeByExtensional (fst fixtureDictionaries) 5 observed) Refl)
  where
    0 observed : RegistryExtensional Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries)
      (afterFinish5 (leafReplay replayed)) (activationCut 4)
    observed = snapshotIntoExtensional (fst fixtureDictionaries) (afterFinish5 (leafReplay replayed)) (activationCut 4) (finish5Snapshot replayed)
