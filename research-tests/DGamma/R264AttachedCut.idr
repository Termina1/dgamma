module DGamma.R264AttachedCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.R263SourceBodyCut
import DGamma.R264InteriorSource
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| On a checked observed prefix of an attached body the cut is strictly
||| inside the core, or coincides with the original core/bundle boundary.
public export
data R264AttachedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (core : Transitions first boundary) -> (bundle : Transitions boundary final) ->
  R263SourceBodyCut (appendTransitions core bundle) word -> Type where
  R264StrictInterior :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, boundary, final : SystemState name key value world error} ->
    {word : List (Action name key value world error, RuleTag)} ->
    {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
    {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
    R264InteriorSource nameEq keyEq owner core bundle cut -> R264AttachedCut nameEq keyEq owner core bundle cut
  R264CoincidentBoundary :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, boundary, final : SystemState name key value world error} ->
    {word : List (Action name key value world error, RuleTag)} ->
    {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
    {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
    (0 same : length word = transitionCount core) ->
    (0 exact : the (state : SystemState name key value world error ** Transitions state final)
      (finishState cut ** sourceResidue cut) = (boundary ** bundle)) ->
    (0 clear : NoLifecycleBy owner (sourceResidue cut)) -> R264AttachedCut nameEq keyEq owner core bundle cut
