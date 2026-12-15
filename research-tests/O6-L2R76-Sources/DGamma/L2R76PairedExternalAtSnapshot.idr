module DGamma.L2R76PairedExternalAtSnapshot

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R72ClassifyExternal

%default total
%unbound_implicits off

||| A checked companion edge with the same label at a snapshot-equal
||| source has the same external role. Negative cases are exclusion proofs,
||| not an inference from the request word on its own.
export
0 pairedExternalAtSnapshot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {a, b, c, d, x, y : SystemState name key value world error} ->
  (left : Transition a b) -> (right : Transition c d) -> (lt : Transitions b x) -> (rt : Transitions d y) ->
  (0 label : transitionAction left = transitionAction right) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) ->
  SameExternalOrchestration ne lt rt -> SameExternalOrchestration ne (MoreTransitions left lt) (MoreTransitions right rt)
pairedExternalAtSnapshot {name} {key} {world} {error} {value} ne {a} {b} {c} {d} left right lt rt label same later =
  case (classifyExternal ne left, classifyExternal ne right) of
    (Yes l, Yes r) => MatchExternalInput (transitionAction left) left lt l right rt r Refl (sym label) later
    (No l, No r) => SkipLeftInternal left lt l (SkipRightInternal right rt r later)
    (Yes l, No r) => void (r (follow left right label (snapshotIntoExtensional ne a c same) l))
    (No l, Yes r) => void (l (follow right left (sym label) (snapshotIntoExtensional ne c a (sym same)) r))
  where
    0 follow : {lf, ll, rf, rl : SystemState name key value world error} ->
      (from : Transition lf ll) -> (to : Transition rf rl) -> (0 read : transitionAction from = transitionAction to) ->
      (0 rows : RegistryExtensional name key world error value ne lf rf) ->
      RootOrchestrationStep ne from -> RootOrchestrationStep ne to
    follow from to read rows (RootInsertStep action) = RootInsertStep (trans (sym read) action)
    follow from to read rows (RootRetireStep {n} row found parent action) =
      RootRetireStep row (trans (sym (extensionalLookup rows n)) found) parent (trans (sym read) action)
    follow from to read rows (RootRemoveStep {n} row found parent action) =
      RootRemoveStep row (trans (sym (extensionalLookup rows n)) found) parent (trans (sym read) action)
