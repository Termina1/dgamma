module DGamma.R264FirstBundleRoot

import DGamma.Calculus
import DGamma.CP3
import DGamma.R264BundleReadback
import DGamma.R264RegistrationRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a nonempty authentic ordered bundle has a first released-key
||| root. The release points into the original core, not some target body.
public export
data R264FirstBundleRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, boundary, final : SystemState name key value world error} ->
  (core : Transitions first boundary) -> Transitions boundary final -> Type where
  R264NoBundleRoot :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, boundary : SystemState name key value world error} -> {core : Transitions first boundary} ->
    R264FirstBundleRoot nameEq keyEq owner core NoTransitions
  R264FirstBundleRead :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, boundary, next, final : SystemState name key value world error} ->
    {core : Transitions first boundary} -> {edge : Transition boundary next} -> {rest : Transitions next final} ->
    (root : name) -> (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq root Root component edge) ->
    (0 release : AttachedRelease name key world error value nameEq owner core component) ->
    (0 orderedLater : OrderedForcedRootBundle nameEq owner core [root] rest) ->
    (0 readLater : R264BundleReadback nameEq keyEq owner core [root] rest) ->
    R264FirstBundleRoot nameEq keyEq owner core (MoreTransitions edge rest)
