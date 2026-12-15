module DGamma.R254FilteredBlockWidth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R254FilterExterior
import DGamma.R254FilterWholeTrace
import DGamma.R254LifeBy
import Data.List
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| For a block entirely approved by the policy, all and only its edges
||| appear in the filtered global word. Internal width follows physically.
public export
0 r254FilteredBlockWidth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor tape) ->
  ({before, afterState : SystemState name key value world error} ->
    (step : Transition before afterState) -> OccursIn step (actorBlockTrace block) ->
    r254LifeBy nameEq actor (transitionAction step) = True) ->
  actorBlockTransitionCount block = length (filter (r254LifeBy nameEq actor) (o19ActionWord tape))
r254FilteredBlockWidth {name} {key} {world} {error} {value} {nameEq} {actor} {tape} block approve =
  trans (sym (o19ActionWordLength (actorBlockTrace block))) (sym (cong length filtered))
  where
    0 filtered : filter (r254LifeBy nameEq actor) (o19ActionWord tape) = o19ActionWord (actorBlockTrace block)
    filtered =
      rewrite sym (blockDecomposition block) in
      rewrite o19ActionWordAppend (traceBeforeBlock block) (appendTransitions (actorBlockTrace block) (traceAfterBlock block)) in
      rewrite o19ActionWordAppend (actorBlockTrace block) (traceAfterBlock block) in
      rewrite filterAppend (r254LifeBy nameEq actor) (o19ActionWord (traceBeforeBlock block))
        (o19ActionWord (actorBlockTrace block) ++ o19ActionWord (traceAfterBlock block)) in
      rewrite filterAppend (r254LifeBy nameEq actor) (o19ActionWord (actorBlockTrace block)) (o19ActionWord (traceAfterBlock block)) in
      rewrite r254FilterExterior nameEq actor (traceBeforeBlock block) (noEarlierLifecycle block) in
      rewrite r254FilterExterior nameEq actor (traceAfterBlock block) (noLaterLifecycle block) in
      rewrite r254FilterWholeTrace (r254LifeBy nameEq actor) (actorBlockTrace block) approve in
      appendNilRightNeutral (o19ActionWord (actorBlockTrace block))
