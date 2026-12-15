module DGamma.R276SuffixExcludesSelectedLife

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19GridCertificationSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R254NativeWordMember
import DGamma.R272ClearExcludesLife

%default total
%unbound_implicits off

||| A real source suffix occurrence is not either selected actor's
||| lifecycle. Only the exclusion forgets physical states; the occurrence
||| supplied to it remains on the original right block's actual suffix.
public export
0 r276SuffixExcludesSelectedLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source leftActor rightActor left right) ->
  {request : Action name key value world error} -> LocatedActionOccurrence request (traceAfterBlock right) ->
  isLifecycleAction request = True -> (Not (actionOwner request = leftActor), Not (actionOwner request = rightActor))
r276SuffixExcludesSelectedLife {leftActor} left right ordered {request} hit lifecycle =
  (o19NoLifecycleWordMember leftActor (traceAfterBlock left) (noLaterLifecycle left) request
    (replace {p = Elem request} (sym (o19OrderedAfterWord left right ordered))
      (snd (o19ElemAppendInjections (o19ActionWord (betweenBlocks ordered))
        (o19ActionWord (actorBlockTrace right) ++ o19ActionWord (traceAfterBlock right)))
        (snd (o19ElemAppendInjections (o19ActionWord (actorBlockTrace right)) (o19ActionWord (traceAfterBlock right)))
          (replace {p = \label => Elem label (o19ActionWord (traceAfterBlock right))} (locatedAction hit)
            (r254NativeWordMember (traceAfterBlock right) (locatedTransition hit) (o19LocatedMember hit)))))) lifecycle,
   r272ClearExcludesLife (noLaterLifecycle right) hit lifecycle)
