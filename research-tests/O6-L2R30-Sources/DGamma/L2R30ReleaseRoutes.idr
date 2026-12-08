module DGamma.L2R30ReleaseRoutes

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Native, ordered root births. The index fixes names AND components;
||| both the evaluator dictionary and checked tag stay visible to consumers.
public export
data RootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> List (name, Component key value world error) ->
  SystemState name key value world error -> SystemState name key value world error -> Type where
  RootsDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {state : SystemState name key value world error} ->
    RootRoute {name} {key} {world} {error} {value} ne ke [] state state
  RootStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {source, middle, final : SystemState name key value world error} ->
    {roots : List (name, Component key value world error)} ->
    (root : name) -> (comp : Component key value world error) ->
    (0 checked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root comp) source = Just (OInsertTag, middle)) ->
    RootRoute {name} {key} {world} {error} {value} ne ke roots middle final ->
    RootRoute {name} {key} {world} {error} {value} ne ke ((root, comp) :: roots) source final

public export
rootRouteTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} ->
  RootRoute {name} {key} {world} {error} {value} ne ke roots source final -> Transitions source final
rootRouteTrace RootsDone = NoTransitions
rootRouteTrace {ne} {ke} (RootStep root comp checked rest) =
  MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag checked) (rootRouteTrace rest)
