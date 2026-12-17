module DGamma.L2R29LicensedRemovalSquare

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29ChildSquare
import DGamma.L2R29ChildRemovals
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the two actual licensed R28 A-then-B Remove events, after their two
||| real sibling retirements. Only common-source guards are checked here.
export
0 licensedRemovalSquare : InternalControlSquare Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (ORemove 1) (ORemove 2)
  (MoreTransitions (controlScheduleEdge False 1) (MoreTransitions (controlScheduleEdge False 2) NoTransitions))
licensedRemovalSquare = transposeRemoveSiblings (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 2 apart
  (worldState (controlScheduleState False 1)) (registry (controlScheduleState False 1))
  {middle = controlScheduleState False 2} {final = controlScheduleState False 3} {tagA = ORemoveTag} {tagB = ORemoveTag}
  (checkedTransitionTargetValid (controlScheduleEdge False 0)) Refl Refl Refl Refl Refl
  where
    0 apart : Not (the Nat 2 = 1)
    apart Refl impossible

||| Transport the validity Boolean at a known singleton R28 cut by the
||| actual observed bindings. Do not equate its proof-carrying registries.
export
0 regroupedCutValidFromObservation : (reached : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 same : runtimeSnapshot (controlScheduleState False 3) = runtimeSnapshot reached) ->
  registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} reached = True
regroupedCutValidFromObservation (MkSystemState ambient (MkCoeffectContext entries unique)) same =
  observe entries unique (cong snapshotBindings same)
  where
    0 observe : (actual : List (Binding Nat (FiberAt Nat Bool (\key => Unit) Unit String))) ->
      (0 keys : UniqueKeys (bindingKeys actual)) ->
      (0 eq : bindings (registry (controlScheduleState False 3)) = actual) ->
      registryWellFormed {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
        @{fst fixtureDictionaries} @{snd fixtureDictionaries} (MkSystemState ambient (MkCoeffectContext actual keys)) = True
    observe _ keys Refl = Refl
