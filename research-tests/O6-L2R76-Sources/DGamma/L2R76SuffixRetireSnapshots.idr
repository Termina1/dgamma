module DGamma.L2R76SuffixRetireSnapshots

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.Metatheory
import DGamma.L2R5Extensional
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeControlShapes
import DGamma.L2R76NatRegistryDecisionCoherence
import DGamma.L2R76ResidentDecisionFrame

%default total
%unbound_implicits off

||| Read the original actual retire source row, transfer it to the mixed
||| input by the source snapshot and its own decider, then consume both
||| checked target shapes. No replacement equality of state proofs is used.
export
0 suffixRetireSnapshots : (nl, nr : DecEq Nat) -> (kl, kr : DecEq Bool) -> (actor : Nat) ->
  (a, b, c, d : SystemState Nat Bool (\_ => Unit) Unit String) -> (tl, tr : RuleTag) ->
  (0 old : checkedApplyAction @{nl} @{kl} (ORetire actor) a = Just (tl, b)) ->
  (0 new : checkedApplyAction @{nr} @{kr} (ORetire actor) c = Just (tr, d)) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) -> runtimeSnapshot b = runtimeSnapshot d
suffixRetireSnapshots nl nr kl kr actor (MkSystemState ambient cells) b c d tl tr old new same =
  case retireSuccessView nl kl actor ambient cells tl b
    (checkedActionProjects nl kl (ORetire actor) (MkSystemState ambient cells) b tl old) of
    MkRetireSuccessView row seen => compareTargets row seen
  where
    0 compareTargets : (row : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{nl} actor cells = Just row) ->
      runtimeSnapshot b = runtimeSnapshot d
    compareTargets row found = trans
      (nativeActionShapeSnapshot b old (nativeRetireShape nl kl actor row (MkSystemState ambient cells) b tl found old))
      (trans (cong (\(MkRuntimeSnapshot world entries) => MkRuntimeSnapshot world (replaceEntries @{nl} actor (retireFiber row) entries)) same)
        (trans (cong (MkRuntimeSnapshot (worldState c)) (snd (snd (natRegistryDecisionCoherence nl nr actor (retireFiber row) (bindings (registry c))))))
          (sym (nativeActionShapeSnapshot d new (nativeRetireShape nr kr actor row c d tr
            (trans (sym (residentDecisionFrame nl nr actor row c))
              (trans (sym (extensionalLookup (snapshotIntoExtensional nl (MkSystemState ambient cells) c same) actor)) found)) new)))))
