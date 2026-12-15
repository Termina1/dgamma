module DGamma.R264BundleReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native checked rows of a supplied ordered bundle. Only an observed
||| insertion grows the local history. Controls retain it and carry the
||| original same-bundle membership, not a cross-bundle generation claim.
public export
data R264BundleReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, boundary : SystemState name key value world error} ->
  (core : Transitions first boundary) -> List name ->
  {start, final : SystemState name key value world error} -> Transitions start final -> Type where
  R264BundleDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, boundary, final : SystemState name key value world error} ->
    {core : Transitions first boundary} -> {prior : List name} ->
    R264BundleReadback nameEq keyEq owner core prior (NoTransitions {state = final})
  R264BundleBirth :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, boundary, start, next, final : SystemState name key value world error} ->
    {core : Transitions first boundary} -> {prior : List name} ->
    {edge : Transition start next} -> {rest : Transitions next final} ->
    (root : name) -> (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq root Root component edge) ->
    (0 reason : AttachedReason nameEq owner core prior component) ->
    (0 later : R264BundleReadback nameEq keyEq owner core (root :: prior) rest) ->
    R264BundleReadback nameEq keyEq owner core prior (MoreTransitions edge rest)
  R264BundleControl :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, boundary, start, next, final : SystemState name key value world error} ->
    {core : Transitions first boundary} -> {prior : List name} ->
    {edge : Transition start next} -> {rest : Transitions next final} ->
    (root : name) -> {action : Action name key value world error} -> (control : O19LocalControl root action) ->
    (0 member : Elem root prior) -> (0 row : R264ControlRow nameEq keyEq Root root control edge) ->
    (0 later : R264BundleReadback nameEq keyEq owner core prior rest) ->
    R264BundleReadback nameEq keyEq owner core prior (MoreTransitions edge rest)
