module DGamma.R258BundleHeadOnTape

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258GlobalBundleSplit
import Decidable.Equality

%default total
%unbound_implicits off

||| Witness the same head on the global native tape, through the owning
||| block's exact split. The global location is not inferred from a name.
public export
0 r258BundleHeadOnTape :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final, cut, next : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (core : Transitions (blockStart block) cut) -> (step : Transition cut next) -> (rest : Transitions next (blockEnd block)) ->
  appendTransitions core (MoreTransitions step rest) = blockBody block ->
  {action : Action name key value world error} -> transitionAction step = action ->
  (hit : LocatedActionOccurrence action tape ** locatedActionOrdinal hit =
    transitionCount (appendTransitions (prefixToBlockOpening block) core))
r258BundleHeadOnTape {cut} {next} block core step rest split labelled =
  (MkLocatedActionOccurrence cut next (appendTransitions (prefixToBlockOpening block) core) step
    (appendTransitions rest (traceAfterBlock block)) labelled
    (r258GlobalBundleSplit block core (MoreTransitions step rest) split) ** Refl)
