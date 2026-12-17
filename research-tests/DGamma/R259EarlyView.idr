module DGamma.R259EarlyView

import DGamma.Calculus
import Decidable.Equality

%default total
%unbound_implicits off

public export
data R259EarlyView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (before : SystemState name key value world error) ->
  Action name key value world error -> RuleTag -> Type where
  R259EarlyMissing : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {before : SystemState name key value world error} ->
    {request : Action name key value world error} -> {expected : RuleTag} ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} request before = Nothing) ->
    R259EarlyView nameEq keyEq before request expected
  R259EarlyChanged : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {before : SystemState name key value world error} ->
    {request : Action name key value world error} -> {expected : RuleTag} ->
    (actual : RuleTag) -> (end : SystemState name key value world error) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} request before = Just (actual, end)) ->
    (0 different : Not (actual = expected)) -> R259EarlyView nameEq keyEq before request expected
  R259EarlyAgrees : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {before : SystemState name key value world error} ->
    {request : Action name key value world error} -> {expected : RuleTag} ->
    (end : SystemState name key value world error) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} request before = Just (expected, end)) ->
    R259EarlyView nameEq keyEq before request expected
