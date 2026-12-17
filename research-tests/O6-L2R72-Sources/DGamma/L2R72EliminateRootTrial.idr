module DGamma.L2R72EliminateRootTrial

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R72RootInsertTrial

%default total
%unbound_implicits off

||| Fully dependent elimination of the generic native trial. The handlers
||| retain the separate lookup result and evaluator equation at each branch.
export
eliminateRootTrial : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root : name} ->
  {comp : Component key value world error} -> {before : SystemState name key value world error} ->
  (0 motive : RootInsertTrial ne ke root comp before -> Type) ->
  ((row : Fiber name key value world error) ->
    (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Just row) ->
    motive (RootAlreadyPresent {ne} {ke} {root} {comp} {before} row found)) ->
  ((0 absent : lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Nothing) ->
    (0 refused : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) before = Nothing) ->
    motive (RootCheckRejected {ne} {ke} {root} {comp} {before} absent refused)) ->
  ((after : SystemState name key value world error) ->
    (0 absent : lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Nothing) ->
    (0 accepted : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) before = Just (OInsertTag, after)) ->
    motive (RootCheckAccepted {ne} {ke} {root} {comp} {before} after absent accepted)) ->
  (trial : RootInsertTrial ne ke root comp before) -> motive trial
eliminateRootTrial motive occupied rejected accepted (RootAlreadyPresent row found) = occupied row found
eliminateRootTrial motive occupied rejected accepted (RootCheckRejected absent refused) = rejected absent refused
eliminateRootTrial motive occupied rejected accepted (RootCheckAccepted after absent done) = accepted after absent done
