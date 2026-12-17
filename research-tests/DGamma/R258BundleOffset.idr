module DGamma.R258BundleOffset

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R236NativeTape
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Absolute index of the first bundle cell: retained prefix, opening,
||| then the actual owner core. The formula does not depend on root count.
public export
0 r258BundleOffset :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final, cut : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (core : Transitions (blockStart block) cut) ->
  transitionCount (appendTransitions (prefixToBlockOpening block) core) =
    transitionCount (traceBeforeBlock block) + S (transitionCount core)
r258BundleOffset block core = trans
  (cong transitionCount (appendTransitionsAssociative (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) NoTransitions) core))
  (r236NativeAppendCount (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) core))
