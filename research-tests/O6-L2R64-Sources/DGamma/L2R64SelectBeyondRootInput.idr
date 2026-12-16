module DGamma.L2R64SelectBeyondRootInput

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R63NativePrefixAvailability
import DGamma.L2R63FirstCompatibleCut
import DGamma.L2R63SelectCheckedRootBirth
import DGamma.L2R64SelectedAfterBarrier

%default total
%unbound_implicits off

||| Produce the least selector result from the actual checked birth and
||| prove that it is strictly past a specified native external predecessor.
||| Retire/Remove classification reads the real source root row. The result
||| retains the selected ordinal and compatibility, not a moved execution.
export
0 selectBeyondRootInput : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (component : Component key value world error) ->
  {first, before, after : SystemState name key value world error} -> (birthSource, next : SystemState name key value world error) ->
  (prior : Transitions first before) -> (barrier : Transition before after) -> (rest : Transitions after birthSource) ->
  (0 isRoot : RootOrchestrationStep ne barrier) ->
  (0 born : checkedApplyAction @{ne} @{ke} (OInsert root Root component) birthSource = Just (OInsertTag, next)) ->
  (slot : Nat **
    (firstCompatibleCut ne ke component (nativePrefixAvailability (appendTransitions prior (MoreTransitions barrier rest))) = Just slot,
     rootCutCompatible name key world error value ne ke component slot
       (nativePrefixAvailability (appendTransitions prior (MoreTransitions barrier rest))) = True,
     (earlier : Nat) -> (0 strict : LT earlier slot) -> rootCutCompatible name key world error value ne ke component earlier
       (nativePrefixAvailability (appendTransitions prior (MoreTransitions barrier rest))) = False,
     LT (transitionCount prior) slot))
selectBeyondRootInput {name} {key} {world} {error} {value} ne ke root component {before} birthSource next prior barrier rest isRoot born =
  case selectCheckedRootBirth ne ke root component birthSource next
    (appendTransitions prior (MoreTransitions barrier rest)) born of
    (slot ** (at, compatible, least)) => (slot ** (at, compatible, least,
      selectedAfterBarrier ne ke component prior barrier rest (classify barrier isRoot) slot at))
  where
    0 classify : {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
      (0 role : RootOrchestrationStep ne edge) -> rootInputAtSource name key world error value ne (transitionAction edge) a = True
    classify edge (RootInsertStep label) = rewrite label in Refl
    classify edge (RootRetireStep cell found parent label) = rewrite label in rewrite found in rewrite parent in Refl
    classify edge (RootRemoveStep cell found parent label) = rewrite label in rewrite found in rewrite parent in Refl
