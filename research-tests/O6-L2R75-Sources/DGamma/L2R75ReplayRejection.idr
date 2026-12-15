module DGamma.L2R75ReplayRejection

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import Data.Maybe
import DGamma.L2R72CheckedAt

%default total
%unbound_implicits off

||| Evidence for rejecting a finite checked replay request. Every prior
||| successful request is kept by the last constructor. The first failing
||| state is real, and the two failure mechanisms are not conflated.
public export
data ReplayRejection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> SystemState name key value world error ->
  List (Action name key value world error, RuleTag) -> Type where
  RejectedAction : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {source : SystemState name key value world error} ->
    {action : Action name key value world error} -> {expected : RuleTag} -> {rest : List (Action name key value world error, RuleTag)} ->
    (0 refusal : checkedApplyAction @{ne} @{ke} action source = Nothing) -> ReplayRejection ne ke source ((action, expected) :: rest)
  RejectedTag : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {source : SystemState name key value world error} ->
    {action : Action name key value world error} -> {expected : RuleTag} -> {rest : List (Action name key value world error, RuleTag)} ->
    (seen : CheckedAt ne ke action source) -> (0 mismatch : Not (resultTag seen = expected)) ->
    ReplayRejection ne ke source ((action, expected) :: rest)
  RejectedAfter : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {source : SystemState name key value world error} ->
    {action : Action name key value world error} -> {expected : RuleTag} -> {rest : List (Action name key value world error, RuleTag)} ->
    (next : SystemState name key value world error) ->
    (0 reached : checkedApplyAction @{ne} @{ke} action source = Just (expected, next)) ->
    ReplayRejection ne ke next rest -> ReplayRejection ne ke source ((action, expected) :: rest)
