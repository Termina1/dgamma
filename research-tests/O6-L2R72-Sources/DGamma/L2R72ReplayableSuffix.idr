module DGamma.L2R72ReplayableSuffix

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| The original suffix grammar inherited from L2R13. Every node
||| pins the original rule, configured dictionaries and exact indexed edge.
||| No candidate right state or new-side proof is supplied here.
public export
data ReplayableSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {oldStart, oldEnd : SystemState name key value world error} -> Transitions oldStart oldEnd -> Type where
  ReplaySuffixEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} ->
    (state : SystemState name key value world error) -> ReplayableSuffix ne ke (NoTransitions {state})
  ReplaySuffixRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} ->
    (before, after : SystemState name key value world error) -> {oldEnd : SystemState name key value world error} ->
    {rest : Transitions after oldEnd} -> (root : name) -> (comp : Component key value world error) ->
    (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) before = Just (OInsertTag, after)) ->
    ReplayableSuffix ne ke rest ->
    ReplayableSuffix ne ke (MoreTransitions (Fired {before} {afterState = after} ne ke (OInsert root Root comp) OInsertTag checked) rest)
  ReplaySuffixRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} ->
    (before, after : SystemState name key value world error) -> {oldEnd : SystemState name key value world error} ->
    {rest : Transitions after oldEnd} -> (actor : name) ->
    (0 checked : checkedApplyAction @{ne} @{ke} (ORetire actor) before = Just (ORetireTag, after)) ->
    ReplayableSuffix ne ke rest ->
    ReplayableSuffix ne ke (MoreTransitions (Fired {before} {afterState = after} ne ke (ORetire actor) ORetireTag checked) rest)
