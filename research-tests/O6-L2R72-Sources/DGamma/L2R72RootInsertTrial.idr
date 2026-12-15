module DGamma.L2R72RootInsertTrial

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| Freshness and acceptance are distinct checks at the same native state.
||| A rejected insertion after a fresh name is a checked-evaluator refusal,
||| not an invented explanation (such as failure of declaration freedom).
public export
data RootInsertTrial : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) ->
  Component key value world error -> SystemState name key value world error -> Type where
  RootAlreadyPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {root : name} ->
    {comp : Component key value world error} -> {before : SystemState name key value world error} ->
    (row : Fiber name key value world error) ->
    (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Just row) ->
    RootInsertTrial ne ke root comp before
  RootCheckRejected : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {root : name} ->
    {comp : Component key value world error} -> {before : SystemState name key value world error} ->
    (0 absent : lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Nothing) ->
    (0 rejected : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root comp) before = Nothing) ->
    RootInsertTrial ne ke root comp before
  RootCheckAccepted : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {root : name} ->
    {comp : Component key value world error} -> {before : SystemState name key value world error} ->
    (after : SystemState name key value world error) ->
    (0 absent : lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Nothing) ->
    (0 accepted : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root comp) before = Just (OInsertTag, after)) ->
    RootInsertTrial ne ke root comp before
