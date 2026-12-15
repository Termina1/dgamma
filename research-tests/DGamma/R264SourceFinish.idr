module DGamma.R264SourceFinish

import DGamma.Calculus
import DGamma.CP3
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264FirstBundleRoot
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Source-only cut readback. A bare core does not acquire a forced
||| bundle; an attached case keeps exactly its original grammar and tape.
public export
data R264SourceFinish :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  {word : List (Action name key value world error, RuleTag)} -> R263SourceBodyCut body word -> Type where
  R264BareSourceFinish :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
    {word : List (Action name key value world error, RuleTag)} -> {cut : R263SourceBodyCut body word} ->
    (0 grammar : ActorLifecycleCore nameEq owner body) -> R264SourceFinish nameEq keyEq owner cut
  R264AttachedSourceFinish :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, boundary, final : SystemState name key value world error} ->
    {word : List (Action name key value world error, RuleTag)} ->
    (nativeCore : Transitions first boundary) -> (nativeBundle : Transitions boundary final) ->
    {cut : R263SourceBodyCut (appendTransitions nativeCore nativeBundle) word} ->
    (0 grammar : ActorLifecycleCore nameEq owner nativeCore) ->
    (0 ordered : OrderedForcedRootBundle nameEq owner nativeCore [] nativeBundle) ->
    (0 placement : R264AttachedCut nameEq keyEq owner nativeCore nativeBundle cut) ->
    (0 firstRoot : R264FirstBundleRoot nameEq keyEq owner nativeCore nativeBundle) ->
    R264SourceFinish nameEq keyEq owner cut
