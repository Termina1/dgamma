module DGamma.L2R20DependentLifecycle

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.CP5L2R1ChildRelocation
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18LifecycleShapes
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Decode the actual native checked insertion, rather than assuming a
||| related registry. Fresh Inactive registration preserves BOTH target
||| resolution and values at the given committed view, even when nonempty.
export
0 checkedInsertKeepsDependencies : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (inserted : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> (deps : List key) -> (view : View name deps) ->
  (source, target : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{nameEq} @{keyEq} (OInsert inserted parent component) source = Just (OInsertTag, target)) ->
  (resolveView @{nameEq} @{keyEq} {value} {world} {error} deps (registry target) = resolveView @{nameEq} @{keyEq} {value} {world} {error} deps (registry source),
   resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} deps view (registry target) = resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} deps view (registry source))
checkedInsertKeepsDependencies {value} {world} {error} nameEq keyEq inserted parent component deps view
  (MkSystemState ambient fibers) target actual =
  case foreignInsertPlanView nameEq keyEq inserted parent component ambient fibers OInsertTag target
    (checkedActionProjects nameEq keyEq (OInsert inserted parent component) (MkSystemState ambient fibers) target OInsertTag actual) of
    MkForeignInsertPlanView absent guards =>
      (resolveViewInactiveInsert {value} {world} {error} nameEq keyEq deps inserted component parent fibers absent,
       resolveCommittedValuesInactiveInsert {value} {world} {error} nameEq keyEq deps view inserted component parent fibers absent)

||| Native Begin replaces a non-provider by a non-provider. Prove the
||| exact provider search invariant at every key, without assuming the
||| subject has an empty dependency list or that the registry is empty.
export
0 providerInInactiveReplacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (wanted : key) -> (actor : name) ->
  (old, next : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (0 present : lookupEntries @{nameEq} actor entries = Just old) ->
  (0 beforeInactive : isActive (fiberLifecycle old) = False) ->
  (0 afterInactive : isActive (fiberLifecycle next) = False) ->
  providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (replaceEntries @{nameEq} actor next entries) =
  providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted entries
providerInInactiveReplacement nameEq keyEq wanted actor old next [] present beforeInactive afterInactive =
  absurd (nothingIsNotJust present)
providerInInactiveReplacement {name} {key} {world} {error} {value}
  nameEq keyEq wanted actor old next (Bind current headFiber :: rest) present beforeInactive afterInactive =
  observe actor current headFiber rest present (decEq @{nameEq} actor current) Refl
    (\found => providerInInactiveReplacement nameEq keyEq wanted actor old next rest found beforeInactive afterInactive)
  where
    0 observe : (selected, current : name) -> (headFiber : Fiber name key value world error) ->
      (rest : List (Binding name (FiberAt name key value world error))) ->
      (0 present : lookupEntries @{nameEq} selected (Bind current headFiber :: rest) = Just old) ->
      (decision : Dec (selected = current)) -> (0 exact : decEq @{nameEq} selected current = decision) ->
      (0 recursive : (0 found : lookupEntries @{nameEq} selected rest = Just old) ->
        providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (replaceEntries @{nameEq} selected next rest) =
        providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted rest) ->
      providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (replaceEntries @{nameEq} selected next (Bind current headFiber :: rest)) =
      providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (Bind current headFiber :: rest)
    observe selected _ headFiber rest present (Yes Refl) exact recursive =
      rewrite exact in rewrite afterInactive in rewrite headInactive in Refl
      where
        0 headMatches : headFiber = old
        headMatches = justInjective (trans (sym observedHead) present)
          where
            0 observedHead : lookupEntries @{nameEq} selected (Bind selected headFiber :: rest) = Just headFiber
            observedHead = rewrite exact in Refl
        0 headInactive : isActive (fiberLifecycle headFiber) = False
        headInactive = trans (cong (\fiber => isActive (fiberLifecycle fiber)) headMatches) beforeInactive
    observe selected current headFiber rest present (No different) exact recursive =
      rewrite exact in headGuard (isActive (fiberLifecycle headFiber) && memberKey @{keyEq} wanted (ownedValues (fiberTable headFiber))) Refl
      where
        0 skippedLookup : lookupEntries @{nameEq} selected (Bind current headFiber :: rest) = lookupEntries @{nameEq} selected rest
        skippedLookup = rewrite exact in Refl
        0 headGuard : (seen : Bool) ->
          (0 observed : (isActive (fiberLifecycle headFiber) && memberKey @{keyEq} wanted (ownedValues (fiberTable headFiber))) = seen) ->
          providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (Bind current headFiber :: replaceEntries @{nameEq} selected next rest) =
          providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (Bind current headFiber :: rest)
        headGuard True observed = rewrite observed in Refl
        headGuard False observed = rewrite observed in recursive (trans (sym skippedLookup) present)
